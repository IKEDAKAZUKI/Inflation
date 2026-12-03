"""Evaluate ultraviolet response fits and a localized curvature feature.

The calculation uses the constant-turn Mukhanov-Sasaki generator and compares
feature-response harmonics obtained from finite-time and direct vacuum inputs.
Run from any directory. Results and sampled arrays are written beside the script.
"""
from pathlib import Path
import argparse
import json
import time
import numpy as np
from scipy.integrate import solve_ivp

ROOT = Path(__file__).resolve().parent


def generator(x, r=2., mass=.3):
    v = 1 / x
    return np.array([[-v, -1, r*v, 0], [1, v, 0, 0],
                     [0, 0, -v, -1], [0, -r*v, 1+(mass*mass+r*r)*v*v, v]])


def harmonic_fit(xs, ys, inverse_term=False, r=2.):
    cols = [np.ones_like(xs), np.cos(r*np.log(xs)), np.sin(r*np.log(xs))]
    if inverse_term:
        cols.append(1/xs)
    design = np.column_stack(cols)
    co = np.linalg.lstsq(design, ys, rcond=None)[0]
    return dict(mean=float(co[0]), amplitude=float(np.hypot(*co[1:3])),
                maximum_absolute_residual=float(np.max(np.abs(ys-design@co))),
                coefficients=co.tolist())


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--rtol', type=float, default=1e-10)
    parser.add_argument('--atol', type=float, default=1e-12)
    parser.add_argument('--tag', default='feature_response')
    args = parser.parse_args()
    start = time.monotonic()
    peaks_starts = np.geomspace(300., 300.*np.exp(2*np.pi), 48)
    peak_scales = peaks_starts[:, None] + np.linspace(0, np.pi, 41)[None, :]
    peak_midpoints = peaks_starts + np.pi/2
    initial_time = 2*peak_scales.max()
    preparation_scales = {origin: np.geomspace(origin, origin*np.exp(np.pi), 1201)
                   for origin in [30., 300.]}
    envelope_scales = np.geomspace(30., 30.*np.exp(2*np.pi), 400)
    feature_scales = np.linspace(100., 140., 800)
    evaluation_times = np.unique(np.r_[10., 5600., 12000., initial_time,
                                      peak_scales.ravel(), preparation_scales[30.],
                                      preparation_scales[300.], envelope_scales, feature_scales])
    print(json.dumps(dict(event='integration_start', terminal=initial_time,
                          sampled_times=len(evaluation_times), rtol=args.rtol)), flush=True)

    def rhs(x, y):
        return (generator(x) @ y.reshape(4, 4)).ravel()

    up = solve_ivp(rhs, (1., initial_time), np.eye(4).ravel(), method='DOP853',
                   rtol=args.rtol, atol=args.atol, t_eval=evaluation_times)
    if not up.success:
        raise RuntimeError(up.message)
    down = solve_ivp(rhs, (1., .001), np.eye(4).ravel(), method='DOP853',
                     rtol=args.rtol, atol=args.atol, t_eval=[.01, .001])
    if not down.success:
        raise RuntimeError(down.message)
    print(json.dumps(dict(event='integration_finished', seconds=time.monotonic()-start,
                          nfev=up.nfev+down.nfev)), flush=True)
    matrices = up.y.T.reshape(-1, 4, 4)

    def at(xs):
        return matrices[np.searchsorted(evaluation_times, xs)]

    late_matrix = {x: down.y[:, i].reshape(4, 4) for i, x in enumerate([.01, .001])}

    def response(xs, late):
        return np.linalg.solve(np.swapaxes(at(xs), -1, -2),
                               np.broadcast_to(late*late_matrix[late][0], (*np.shape(xs),4))[...,None])[...,0]

    def coefficient(xs, late, vacuum_time=None):
        w = response(xs, late)
        if vacuum_time is None:
            cov = .5*np.broadcast_to(np.eye(4), (*np.shape(xs), 4, 4))
        else:
            sf = at(xs) @ np.linalg.inv(at(vacuum_time))
            cov = .5*sf @ np.swapaxes(sf, -1, -2)
        wcov = np.einsum('...i,...ij->...j', w, cov)
        variance = np.einsum('...i,...i->...', wcov, w)
        return -2*w[..., 1]*wcov[..., 0]/variance

    w = response(envelope_scales, .01)
    f = np.sum(w[:, :2]**2, axis=1)/np.sum(w**2, axis=1)
    peak_coeff = coefficient(peak_scales, .001, initial_time)
    peak_direct = coefficient(peak_scales, .001)
    peaks = np.max(np.abs(peak_coeff), axis=1)
    direct_peaks = np.max(np.abs(peak_direct), axis=1)
    peak_fit = harmonic_fit(peak_midpoints, peaks)
    direct_fit = harmonic_fit(peak_midpoints, direct_peaks)
    preparation_fits = {}
    for origin, xs in preparation_scales.items():
        s = at(10.) @ np.linalg.inv(at(xs))
        tau = np.linalg.det(s[:, :2, :2])
        fit = harmonic_fit(xs, tau, inverse_term=True)
        fit['tau_min'] = float(np.min(tau))
        fit['tau_max'] = float(np.max(tau))
        fit['sample_count'] = len(xs)
        preparation_fits[str(origin)] = fit

    feature_coefficient = coefficient(feature_scales, .01, 5600.)
    omega = np.kron(np.eye(2), np.array([[0.,1.],[-1.,0.]]))
    defect = at(initial_time) @ omega @ at(initial_time).T-omega
    report = dict(parameters=dict(r=2., m_bare_over_H=.3),
                  solver=dict(method='DOP853', rtol=args.rtol, atol=args.atol,
                              basis_reference=1., maximum_x=float(initial_time),
                              nfev=up.nfev+down.nfev, seconds=time.monotonic()-start),
                  peak_protocol=dict(observation_x=.001, window_count=48,
                                     samples_per_window=41, window_length=float(np.pi),
                                     window_start_min=float(peaks_starts.min()),
                                     window_start_max=float(peaks_starts.max()),
                                     vacuum_preparation_x=float(initial_time)),
                  peak_fit=peak_fit, direct_vacuum_peak_fit=direct_fit,
                  peak_amplitude_relative_initialization_change=float(
                      abs(direct_fit['amplitude']-peak_fit['amplitude'])/peak_fit['amplitude']),
                  ultraviolet_response_fits=preparation_fits,
                  envelope_fit=harmonic_fit(envelope_scales, f, inverse_term=True),
                  envelope_fit_above_300=harmonic_fit(
                      envelope_scales[envelope_scales>300],f[envelope_scales>300],inverse_term=True),
                  feature_coefficient_range=[float(min(feature_coefficient)),float(max(feature_coefficient))],
                  terminal_symplectic_defect=float(np.linalg.norm(defect, ord=2)))
    (ROOT/(args.tag+'_results.json')).write_text(json.dumps(report, indent=2)+'\n')
    np.savetxt(ROOT/(args.tag+'_peak_data.csv'),
               np.column_stack([peak_midpoints, peaks, direct_peaks]), delimiter=',',
               header='x_midpoint,peak_abs_coefficient,peak_abs_coefficient_direct_vacuum',
               comments='')
    np.savez_compressed(ROOT/(args.tag+'_data.npz'),
                        envelope_x=envelope_scales, envelope_f=f,
                        feature_x=feature_scales, feature_coefficient=feature_coefficient,
                        peak_x=peak_scales, peak_coefficient=peak_coeff,
                        peak_direct_coefficient=peak_direct)
    print(json.dumps(report, indent=2), flush=True)


if __name__ == '__main__':
    main()

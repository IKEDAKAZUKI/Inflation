"""Evaluate the modulation law at a common observation time.

The full constant-turn Mukhanov-Sasaki generator evolves a fundamental matrix.
Its identity value at x=1 fixes the basis of classical solutions. Numerical
extrema are sampled on the stated deterministic grid. The output records
finite-scale errors, tolerance refinement and the period-amplitude bounds.
"""
from pathlib import Path
import json
import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import brentq
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt

ROOT=Path(__file__).resolve().parent
R=1.5
M=.3
TMIN=100.
TMAX=10000.
RATIO=1.e-7

def generator(x,r=R,m=M):
    v=1/x
    return np.array([[-v,-1,r*v,0],[1,v,0,0],[0,0,-v,-1],
                     [0,-r*v,1+(m*m+r*r)*v*v,v]])

def sample_grid():
    # Dense UV-end sampling resolves the fast O(1/t) correction where largest.
    return np.unique(np.r_[np.geomspace(TMIN,TMAX,4001),
                           np.linspace(TMIN,400.,2001)])

def propagate(rtol,atol,q=RATIO):
    def rhs(x,y):
        return (generator(x)@y.reshape(4,4)).ravel()
    initial=np.eye(4).ravel()
    up=solve_ivp(rhs,(1.,TMAX),initial,method='DOP853',
                 dense_output=True,rtol=rtol,atol=atol)
    down=solve_ivp(rhs,(1.,q*TMIN),initial,method='DOP853',
                   dense_output=True,rtol=rtol,atol=atol)
    if not up.success or not down.success:
        raise RuntimeError('Fundamental-matrix integration failed')
    t=sample_grid()
    w=[]
    sym=[]
    omega=np.kron(np.eye(2),np.array([[0.,1.],[-1.,0.]]))
    for x in t:
        u=up.sol(x).reshape(4,4)
        ell=q*x
        # Multiplication by ell removes an irrelevant large IR scale.
        row=ell*down.sol(ell).reshape(4,4)[0]
        w.append(np.linalg.solve(u.T,row))
        sym.append(np.linalg.norm(u@omega@u.T-omega,ord=2))
    w=np.asarray(w)
    aa=np.einsum('ij,ij->i',w[:,:2],w[:,:2])
    bb=np.einsum('ij,ij->i',w[:,2:],w[:,2:])
    ab=np.einsum('ij,ij->i',w[:,:2],w[:,2:])
    af2=np.sqrt((aa-bb)**2+4*ab*ab)/(aa+bb)
    f=aa/(aa+bb)
    return dict(t=t,ell=q*t,w=w,f=f,af2=af2,
                symplectic_defect=float(max(sym)),nfev=up.nfev+down.nfev)

def direct_rows():
    vals=[]
    for t in [100.,300.,1000.,3000.,10000.]:
        def rhs(x,y): return (generator(x)@y.reshape(4,4)).ravel()
        sol=solve_ivp(rhs,(t,RATIO*t),np.eye(4).ravel(),method='DOP853',
                      rtol=2e-12,atol=2e-14)
        if not sol.success: raise RuntimeError('Direct check failed')
        row=sol.y[:,-1].reshape(4,4)[0]*RATIO*t
        vals.append((t,row))
    return vals

def period_optima():
    out=[]
    for p in (1,2):
        r=brentq(lambda x:x*x*np.tanh(np.pi*x/2)-4*p,.1,10.)
        factor=np.exp(-2*np.pi*p/r)/np.cosh(np.pi*r/2)
        out.append(dict(number_of_periods=p,optimal_abs_r=float(r),
                        maximum_factor=float(factor),
                        maximum_high_k_harmonic_for_gmax_point05=float(.025*factor)))
    return out

def main():
    ref=propagate(2e-12,2e-14)
    check=propagate(2e-10,2e-12)
    late=propagate(2e-12,2e-14,q=RATIO/10.)
    t=ref['t']
    a=1/np.cosh(np.pi*R/2)
    err=np.abs(ref['af2']-a)
    # Equal-log weighting for the fit, independent of dense UV sampling.
    tf=np.geomspace(TMIN,TMAX,4001)
    idx=np.searchsorted(t,tf)
    design=np.c_[np.ones(len(tf)),np.cos(R*np.log(tf)),np.sin(R*np.log(tf))]
    coeff=np.linalg.lstsq(design,ref['f'][idx],rcond=None)[0]
    direct_error=[]
    # Comparison with an independent propagation starting at each feature.
    for x,row in direct_rows():
        # The interval endpoints occur exactly on the sampling grid and permit
        # a direct comparison with independently propagated response rows.
        if x in (TMIN,TMAX):
            j=np.where(t==x)[0][0]
            direct_error.append(float(np.linalg.norm(row-ref['w'][j])/
                                      np.linalg.norm(row)))
    report={
        'r':R,'m_bare_over_H':M,'M_s_squared_over_H_squared':R*R+M*M,
        't_min':TMIN,'t_max':TMAX,'late_to_feature_conformal_time_ratio':RATIO,
        'e_folds_feature_to_observation':float(-np.log(RATIO)),
        'sample_count':len(t),'sampling':'4001 log-spaced scales plus 2001 linear scales in [100,400]',
        'log_period_count':float(R*np.log(TMAX/TMIN)/(2*np.pi)),
        'asymptotic_relative_modulation':float(a),
        'sampled_max_absolute_error_in_2Af':float(err.max()),
        'scale_at_sampled_max_error':float(t[np.argmax(err)]),
        'sampled_max_fractional_error_in_2Af':float(err.max()/a),
        'two_Af_at_t_min':float(ref['af2'][0]),
        'two_Af_at_t_max':float(ref['af2'][-1]),
        'max_change_2Af_under_tolerance_refinement':float(max(abs(ref['af2']-check['af2']))),
        'max_change_f_under_tolerance_refinement':float(max(abs(ref['f']-check['f']))),
        'max_change_2Af_after_2p3_more_e_folds':float(max(abs(ref['af2']-late['af2']))),
        'max_change_f_after_2p3_more_e_folds':float(max(abs(ref['f']-late['f']))),
        'fit_mean_f':float(coeff[0]),'fit_relative_harmonic':float(2*np.hypot(coeff[1],coeff[2])),
        'fit_max_abs_residual_f':float(max(abs(design@coeff-ref['f'][idx]))),
        'uv_symplectic_defect_refined':ref['symplectic_defect'],
        'endpoint_row_direct_check_max_relative_error':max(direct_error),
        'g_at_t_min':.05,'g_at_t_max':.05*TMIN/TMAX,
        'log_harmonic_amplitude_at_t_min':float(.05*a/2),
        'log_harmonic_amplitude_at_t_max':float(.05*TMIN/TMAX*a/2),
        'feature_width_H_delta_t':1e-5,
        'gaussian_feature_min_carrier_factor':float(np.exp(-2*(TMAX*1e-5)**2)),
        'gaussian_ln_k_resolution_for_90pct_carrier':float(np.sqrt(-np.log(.9)/2)/TMAX),
    }
    report['fixed_lambda_period_optima'] = period_optima()
    (ROOT/'modulation_regime_results.json').write_text(json.dumps(report,indent=2)+'\n')
    np.savetxt(ROOT/'modulation_regime_data.csv',np.c_[t,ref['ell'],ref['f'],ref['af2'],err],
               delimiter=',',header='x_feature,x_late,f,two_A_f,absolute_error_in_two_A_f',comments='')
    print(json.dumps(report,indent=2),flush=True)
    plt.rcParams.update({'font.size':10,'axes.spines.top':False,'axes.spines.right':False})
    fig,axes=plt.subplots(1,3,figsize=(12.0,3.45),constrained_layout=True)
    z=np.linspace(.4,4,400)
    axes[0].plot(z,1/np.cosh(np.pi*z/2),color='#245a81')
    axes[0].axvline(2*np.pi/np.log(100),ls='--',color='#b2543c',label='One period over $k_{\\max}/k_{\\min}=100$')
    axes[0].axvline(R,ls=':',color='0.35')
    axes[0].set(xlabel=r'$|r|$',ylabel=r'$\\mathrm{sech}(\\pi|r|/2)$'.replace('\\\\','\\'),title='(a) Period and contrast')
    axes[0].legend(fontsize=7,loc='upper right')
    axes[1].semilogx(t,ref['af2'],lw=.8,color='#245a81',label='Finite scales')
    axes[1].axhline(a,color='#b2543c',ls='--',label='Asymptotic law')
    axes[1].set(xlabel=r'$x_{\\rm feat}$'.replace('\\\\','\\'),ylabel=r'$2A_f$',title='(b) Common observation time')
    axes[1].legend(fontsize=8)
    axes[2].semilogx(t,ref['f'],lw=1,color='#245a81',label='Exact response')
    axes[2].semilogx(tf,design@coeff,color='#b2543c',ls='--',label='Logarithmic harmonic fit')
    axes[2].set(xlabel=r'$x_{\\rm feat}$'.replace('\\\\','\\'),ylabel=r'$f$',title='(c) Feature envelope')
    axes[2].legend(fontsize=8)
    fig.savefig(ROOT/'modulation_regime.pdf')
    fig.savefig(ROOT/'modulation_regime.png',dpi=180)

if __name__=='__main__': main()

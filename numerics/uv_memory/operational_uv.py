"""Explicit bounded-occupation probe for the ultraviolet channel family.

The constant-turn Mukhanov-Sasaki generator uses dimensionless quadratures
with hbar=1.
The initial entropy state is vacuum. A fixed curvature thermal state with
mean occupation n is used for both preparation-time sequences.

Run: python operational_uv.py [--rtol 1e-10] [--tmax 32000]
"""
from pathlib import Path
import argparse, json
import numpy as np
from scipy.integrate import solve_ivp
from scipy.special import erf


def generator(t, r, m):
    return np.array([[-1/t,-1,r/t,0], [1,1/t,0,0],
                     [0,0,-1/t,-1],[0,-r/t,1+(m*m+r*r)/(t*t),1/t]])


def free_rotation(t, x):
    c, s = np.cos(t-x), np.sin(t-x)
    q = np.array([[c,-s],[s,c]])
    return np.kron(np.eye(2), q)


def mixing_rotation(theta):
    c, s = np.cos(theta), np.sin(theta)
    return np.block([[c*np.eye(2),s*np.eye(2)],[-s*np.eye(2),c*np.eye(2)]])


def locked_time(x,r,phi,j):
    target=x*np.exp(2*(phi+np.pi*j*np.sign(r))/r)
    return float(x+np.pi*j+2*np.pi*np.floor((target-x-np.pi*j)/(2*np.pi)+0.5))


def thermal_output(s,n):
    a,b=s[:2,:2],s[:2,2:]
    return (n+.5)*(a@a.T)+.5*(b@b.T)


def homodyne_tv(v0,v1):
    v0,v1=max(v0,v1),min(v0,v1)
    k=v0/v1
    if abs(k-1)<1e-13:
        return 0.
    return float(erf(np.sqrt(k*np.log(k)/(2*(k-1))))-
                 erf(np.sqrt(np.log(k)/(2*(k-1)))))


def evaluate(r=2.,m=.3,x=10.,n=1.,rtol=1e-10,tmax=32000.):
    pairs={j:(locked_time(x,r,0.,j),locked_time(x,r,np.pi/2,j))
           for j in (1,2)}
    pairs={j:ts for j,ts in pairs.items() if max(ts)<=tmax}
    if not pairs:
        raise ValueError('tmax must exceed the first explicit preparation pair')
    terminals=[t for t in (4000.,8000.,16000.,32000.,64000.) if t<=tmax]
    times=sorted(set([t for ts in pairs.values() for t in ts]+terminals+[float(tmax)]))
    sol=solve_ivp(lambda t,y:(generator(t,r,m)@y.reshape(4,4)).ravel(),
                  (x,tmax),np.eye(4).ravel(),t_eval=times,method='DOP853',
                  rtol=rtol,atol=rtol*.01)
    if not sol.success: raise RuntimeError(sol.message)
    matrices={t:sol.y[:,i].reshape(4,4) for i,t in enumerate(times)}
    om=np.kron(np.eye(2),np.array([[0,1],[-1,0]]))
    result={'parameters':dict(r=r,m=m,x=x,n=n,rtol=rtol,tmax=tmax),
            'nfev':sol.nfev,'terminals':[], 'finite_pairs':[]}
    for t in terminals:
        s=np.linalg.inv(matrices[t])
        f=s@free_rotation(t,x)@mixing_rotation(r/2*np.log(t/x))
        a,b=f[:2,:2],f[:2,2:]
        vb=.5*(a@a.T+b@b.T)
        v0=vb+n*(a@a.T)
        v1=vb+n*(b@b.T)
        d=float(np.linalg.norm(f-np.eye(4),2))
        kmin=1+n*(1-2*d)/(.5*(1+d)**2+(n+.5)*d*d)
        result['terminals'].append({
            'T':t,'d':d,'F':f.tolist(),'X0':a.tolist(),'X1':b.tolist(),
            'Y0':(.5*b@b.T).tolist(),'Y1':(.5*a@a.T).tolist(),
            'vacuum_covariance':vb.tolist(),
            'V0':v0.tolist(),'V1':v1.tolist(),
            'gap_min_eig':float(np.linalg.eigvalsh(v0-v1).min()),
            'analytic_gap_lower_bound':n*(1-2*d),
            'q_variance_ratio':float(v0[0,0]/v1[0,0]),
            'q_homodyne_tv':homodyne_tv(v0[0,0],v1[0,0]),
            'variance_ratio_lower_bound':kmin,
            'homodyne_tv_lower_bound':homodyne_tv(kmin,1.),
            'symplectic_defect':float(np.linalg.norm(f.T@om@f-om,2))})
    for j,(t0,t1) in pairs.items():
        s0,s1=(np.linalg.inv(matrices[t]) for t in (t0,t1))
        v0,v1=thermal_output(s0,n),thermal_output(s1,n)
        result['finite_pairs'].append({
        'j':j,
        'x0_phase_zero':t0,'x0_phase_half_pi':t1,
        'phase_errors':[float(r/2*np.log(t0/x)-np.pi*j*np.sign(r)),
                        float(r/2*np.log(t1/x)-(np.pi*j*np.sign(r)+np.pi/2))],
        'V0':v0.tolist(),'V1':v1.tolist(),
        'q_variance_ratio':float(v0[0,0]/v1[0,0]),
        'q_homodyne_tv':homodyne_tv(v0[0,0],v1[0,0]),
        'tau0':float(np.linalg.det(s0[:2,:2])),
        'tau1':float(np.linalg.det(s1[:2,:2])),
        'symplectic_defect_max':max(float(np.linalg.norm(s.T@om@s-om,2)) for s in (s0,s1)),
        'vacuum_covariance_difference':float(np.linalg.norm(.5*(s0@s0.T-s1@s1.T),2))})
    result['finite_pair']=result['finite_pairs'][0]
    return result

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--rtol',type=float,default=1e-10)
    p.add_argument('--tmax',type=float,default=32000.)
    p.add_argument('--output',default='operational_uv_results.json')
    a=p.parse_args()
    result=evaluate(rtol=a.rtol,tmax=a.tmax)
    Path(a.output).write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({'nfev':result['nfev'],'finite_pairs':result['finite_pairs'],
                     'convergence':[{k:v for k,v in z.items() if k in
                       ('T','d','q_homodyne_tv','gap_min_eig','symplectic_defect')}
                        for z in result['terminals']]},indent=2))

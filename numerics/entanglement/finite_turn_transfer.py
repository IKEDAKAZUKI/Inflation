"""Finite-turn Gaussian-channel benchmark and three-mode reference entanglement.

All logarithmic negativities use natural logarithms and vacuum covariance I/2.
Run from any directory. Outputs are written beside this script.
"""
from pathlib import Path
import argparse
import json
import time
from concurrent.futures import ProcessPoolExecutor

import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import brentq
from scipy.linalg import block_diag, cholesky, eigvalsh

ROOT = Path(__file__).resolve().parent
EPS = 1e-4
N_ON, N_OFF, WIDTH = -2.5, 1.5, 0.3
X_LAMBDA, X_INITIAL, N_FINAL = 20., 250., 6.
J = np.array([[0., 1.], [-1., 0.]])
OMEGA4 = np.kron(np.eye(2), J)
Z = np.diag([1., -1.])

def n_of_x(x):
    return -np.log((1-EPS)*x)/(1-EPS)

def x_of_n(n):
    return np.exp(-(1-EPS)*n)/(1-EPS)

def turn(n, r0=1.2):
    return r0/2*(np.tanh((n-N_ON)/WIDTH)-np.tanh((n-N_OFF)/WIDTH))

def generator(x, r0, mass):
    c = 1/((1-EPS)*x)
    r = turn(n_of_x(x), r0)
    h = -np.array([[1.,c,0.,0.], [c,1.,-r*c,0.],
                   [0.,-r*c,1.+(mass**2+r**2)*c*c,c], [0.,0.,c,1.]])
    return OMEGA4 @ h

def propagate(x0, xs, r0=1.2, mass=.5, rtol=1e-11, atol=1e-13, dense=False):
    fun = lambda x,y: (generator(x,r0,mass) @ y.reshape(4,4)).ravel()
    sol = solve_ivp(fun, (x0,float(xs[-1])), np.eye(4).ravel(),
                    t_eval=xs, method='DOP853', rtol=rtol, atol=atol,
                    dense_output=dense)
    if not sol.success:
        raise RuntimeError(sol.message)
    if dense:
        return sol
    return sol.y.T.reshape(-1,4,4)

def prepare(r0=1.2, mass=.5, rtol=1e-11, atol=1e-13):
    si = propagate(X_INITIAL,[X_LAMBDA],r0,mass,rtol,atol)[0]
    return si @ si.T / 2

def local_normalize(v):
    """Local one-mode symplectic transformations improve conditioning.

    A diagonal symplectic squeeze first equalizes the two diagonal entries.
    An orthogonal symplectic rotation then diagonalizes each local block, and
    a second squeeze makes it isotropic. Logarithmic negativity is invariant.
    """
    n = len(v)//2
    ts=[]
    for i in range(n):
        b=v[2*i:2*i+2,2*i:2*i+2]
        s=(b[1,1]/b[0,0])**.25
        d=np.diag([s,1/s])
        b1=d@b@d
        ev,u=np.linalg.eigh(b1)
        if np.linalg.det(u)<0:
            u[:,0]*=-1
        if np.min(ev)<=0:
            raise ArithmeticError(f'Nonpositive marginal {ev}')
        z=(ev[1]/ev[0])**.25
        t=np.diag([z,1/z])@u.T@d
        ts.append(t)
    t=block_diag(*ts)
    w=t@v@t.T
    return (w+w.T)/2

def symplectic_eigenvalues(v):
    n=len(v)//2
    om=np.kron(np.eye(n),J)
    l=cholesky(v,lower=True)
    eig=eigvalsh(1j*(l.T@om@l))
    return eig[n:]

def negativity(v, transpose_modes):
    v=local_normalize(v)
    p=np.ones(len(v))
    for mode in transpose_modes:
        p[2*mode+1]=-1
    pt=p[:,None]*v*p[None,:]
    nus=symplectic_eigenvalues(pt)
    return float(np.maximum(0.,-np.log(2*nus)).sum())

def balanced_propagator(s):
    """Remove local output squeezing before forming covariance products.

    For each two-row block S_i = U diag(s1,s2) V^T, choose det U = 1.
    Multiplication by diag(sqrt(s2/s1),sqrt(s1/s2)) U^T is a local
    symplectic change of coordinates and gives sqrt(s1*s2) V^T.
    Evaluating this expression avoids cancellation in large covariance entries.
    """
    rows=[]
    for j in range(2):
        u,d,vh=np.linalg.svd(s[j*2:j*2+2,:],full_matrices=False)
        if np.linalg.det(u)<0:
            u[:,1]*=-1
            vh[1,:]*=-1
        rows.append(np.sqrt(d.prod())*vh)
    return np.vstack(rows)

def full_covariance(s, env, n=.2):
    s=balanced_propagator(s)
    a=n+.5
    c=np.sqrt(n*(n+1))
    v=np.zeros((6,6))
    v[:2,:2]=a*np.eye(2)
    v[2:4,2:4]=env
    v[4:,4:]=a*np.eye(2)
    v[:2,4:]=c*Z
    v[4:,:2]=c*Z
    evolve=block_diag(s,np.eye(2))
    return evolve@v@evolve.T

def quantities(s, sig, n=.2):
    v=full_covariance(s,sig[2:,2:],n)
    sr=v[np.ix_([0,1,4,5],[0,1,4,5])]
    er=v[2:,2:]
    return negativity(sr,[1]),negativity(er,[1]),negativity(v,[2])

def benchmark(samples=1201, rtol=1e-11, atol=1e-13):
    ns=np.linspace(n_of_x(X_LAMBDA),N_FINAL,samples)
    sig=prepare(rtol=rtol,atol=atol)
    sol=propagate(X_LAMBDA,x_of_n(ns),rtol=rtol,atol=atol,dense=True)
    ss=sol.y.T.reshape(-1,4,4)
    tau=np.linalg.det(ss[:,:2,:2])
    zeros=np.where(np.diff(np.sign(tau))!=0)[0]
    roots=[brentq(lambda n:np.linalg.det(sol.sol(x_of_n(n)).reshape(4,4)[:2,:2]),
                  ns[i],ns[i+1],xtol=1e-12) for i in zeros]
    env=sig[2:,2:]
    gref=[]
    gout=[]
    en={.2:[],1.:[],10.:[]}
    er=[]
    total=[]
    sp=[]
    sp_balanced=[]
    for s in ss:
        a,b=s[:2,:2],s[:2,2:]
        output=a@sig[:2,:2]@a.T+b@env@b.T
        gref.append(1/(2*np.sqrt(np.linalg.det((s@sig@s.T)[:2,:2]))))
        gout.append(1/(2*np.sqrt(np.linalg.det(output))))
        for n in en:
            if n==.2:
                sr,ee,tt=quantities(s,sig,n)
                er.append(ee)
                total.append(tt)
            else:
                v=full_covariance(s,env,n)
                sr=negativity(v[np.ix_([0,1,4,5],[0,1,4,5])],[1])
            en[n].append(sr)
        sp.append(np.linalg.norm(s@OMEGA4@s.T-OMEGA4,ord=np.inf))
        sb=balanced_propagator(s)
        sp_balanced.append(np.linalg.norm(sb@OMEGA4@sb.T-OMEGA4,ord=np.inf))
    out={'N':ns,'tau':tau,'purity_reference':np.array(gref),
         'purity_channel':np.array(gout),'E_ER':np.array(er),
         'E_SER':np.array(total),'symplectic_defect':np.array(sp),
         'balanced_symplectic_defect':np.array(sp_balanced),
         **{f'E_SR_n{n:g}':np.array(a) for n,a in en.items()}}
    targets=[n_of_x(X_LAMBDA),-.3,0.,.5,1.,1.5,2.,3.,6.]+roots
    points=[]
    for nn in targets:
        s=sol.sol(x_of_n(nn)).reshape(4,4)
        sr,ee,tt=quantities(s,sig)
        points.append({'N':float(nn),'tau':float(np.linalg.det(s[:2,:2])),
                       'E_SR':sr,'E_ER':ee,'E_SER':tt})
    inside=(ns>=roots[0])&(ns<=roots[1])
    info={'parameters':{'epsilon':EPS,'N_on':N_ON,'N_off':N_OFF,'w':WIDTH,
                        'x_Lambda':X_LAMBDA,'x_i':X_INITIAL,'N_f':N_FINAL,
                        'r0':1.2,'m_bare_over_H':.5,'n_transfer':.2},
          'rtol':rtol,'atol':atol,'samples':samples,'entropy_covariance':env.tolist(),
          'entropy_symplectic_eigenvalue':float(np.sqrt(np.linalg.det(env))),
          'tau_zero_times':roots,'initial_total_negativity':float(2*np.arcsinh(np.sqrt(.2))),
          'max_total_negativity_error':float(np.max(np.abs(np.array(total)-2*np.arcsinh(np.sqrt(.2))))),
          'max_symplectic_defect':float(max(sp)),
          'max_balanced_symplectic_defect':float(max(sp_balanced)),
          'min_entropy_reference_negativity_during_tau_negative':float(np.min(np.array(er)[inside])),
          'max_curvature_reference_negativity_during_tau_negative':float(np.max(np.array(en[.2])[inside])),
          'max_purity_difference':float(np.max(np.abs(np.array(gout)-gref))),
          'points':points}
    return out,info

def map_point(args):
    r0,mass=args
    ns=np.linspace(n_of_x(X_LAMBDA),N_FINAL,701)
    sig=prepare(r0,mass,rtol=1e-10,atol=1e-12)
    ss=propagate(X_LAMBDA,x_of_n(ns),r0,mass,rtol=1e-10,atol=1e-12)
    tau=np.linalg.det(ss[:,:2,:2])
    v=full_covariance(ss[-1],sig[2:,2:],1.)
    sr=v[np.ix_([0,1,4,5],[0,1,4,5])]
    return float(tau[-1]),int(np.sum(np.diff(np.sign(tau))!=0)),negativity(sr,[1])

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--grid',action='store_true')
    parser.add_argument('--grid-size',type=int,default=41)
    parser.add_argument('--workers',type=int,default=2)
    parser.add_argument('--check',action='store_true')
    args=parser.parse_args()
    data,info=benchmark()
    np.savez(ROOT/'finite_turn_lines.npz',**data)
    names=list(data)
    np.savetxt(ROOT/'finite_turn_lines.csv',np.column_stack([data[k] for k in names]),
               delimiter=',',header=','.join(names),comments='')
    if args.check:
        other,check=benchmark(rtol=2e-12,atol=2e-14)
        info['tolerance_check']={'rtol':check['rtol'],'atol':check['atol'],
            'maximum_absolute_changes':{k:float(np.max(np.abs(data[k]-other[k])))
                                        for k in data if k not in ['N','symplectic_defect']},
            'total_negativity_error':check['max_total_negativity_error'],
            'symplectic_defect':check['max_symplectic_defect']}
    (ROOT/'finite_turn_summary.json').write_text(json.dumps(info,indent=2)+'\n')
    print(json.dumps(info,indent=2),flush=True)
    if args.grid:
        start=time.time()
        rs=np.linspace(.75,1.65,args.grid_size)
        ms=np.linspace(.25,.85,args.grid_size)
        with ProcessPoolExecutor(max_workers=args.workers) as pool:
            values=list(pool.map(map_point,[(r,m) for m in ms for r in rs],chunksize=4))
        grid=np.array(values).reshape(len(ms),len(rs),3)
        np.savez(ROOT/'finite_turn_grid.npz',r0=rs,mass=ms,values=grid)
        np.savetxt(ROOT/'finite_turn_grid.csv',
                   np.array([[r,m,*v] for m,row in zip(ms,grid) for r,v in zip(rs,row)]),
                   delimiter=',',header='r0,m_bare_over_H,tau_final,sign_changes,E_SR_n1',comments='')
        print(f'Grid completed in {time.time()-start:.1f} s',flush=True)

if __name__=='__main__':
    main()

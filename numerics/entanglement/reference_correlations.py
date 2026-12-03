"""Reference correlations for the finite-turn Gaussian benchmark.

The covariance is ordered as S,E,R,P, where P purifies the initial entropy
mode E. Logarithms are natural and vacuum covariance is I/2. Place this
script beside finite_turn_transfer.py and run it from any directory.
Outputs are written beside this script. The calculation also verifies the
purity, information identities, and conditional-information bounds.
"""
from pathlib import Path
import json
import numpy as np
from scipy.linalg import block_diag
import finite_turn_transfer as dyn

ROOT = Path(__file__).resolve().parent
OCCUPATION = .2
PHYSICALITY_TOLERANCE = 1e-8
IDENTITY_TOLERANCE = 1e-8

def h(n):
    """Entropy of one thermal mode with nonnegative mean occupation n."""
    n = np.asarray(n, dtype=float)
    if not np.all(np.isfinite(n)) or np.any(n < 0):
        raise ValueError('Thermal occupations must be finite and nonnegative')
    positive = n > 0
    result = np.zeros_like(n)
    result[positive] = (n[positive]+1)*np.log1p(n[positive])-n[positive]*np.log(n[positive])
    return float(result) if result.ndim == 0 else result

def reduction(v, modes):
    indices = [j for mode in modes for j in (2*mode,2*mode+1)]
    return v[np.ix_(indices,indices)]

def entropy(v):
    """Von Neumann entropy from the Gaussian symplectic eigenvalues.

    Local symplectic transformations leave this entropy invariant. Small
    negative occupations from roundoff are clipped after the physicality
    check, including pure states with eigenvalues close to one half.
    """
    v = dyn.local_normalize(v)
    nus = dyn.symplectic_eigenvalues(v)
    if not np.all(np.isfinite(nus)) or nus.min() < .5-PHYSICALITY_TOLERANCE:
        raise ArithmeticError(f'Unphysical symplectic spectrum {nus}')
    return float(np.sum(h(np.maximum(nus-.5, 0.))))

def mutual(v, a, b):
    return entropy(reduction(v,a))+entropy(reduction(v,b))-entropy(reduction(v,a+b))

def conditional(v,a,b,c):
    return (entropy(reduction(v,a+c))+entropy(reduction(v,b+c))
            -entropy(reduction(v,c))-entropy(reduction(v,a+b+c)))

def purification(env,n=OCCUPATION):
    """Pure SERP covariance from the SR TMSV and a purification of E.

    A thermal covariance nu*I is purified by a two-mode squeezed state.
    The determinant-one matrix sqrt(env/nu) maps its E block to env.
    Every real 2 by 2 determinant-one matrix is symplectic.
    """
    if n < 0 or not np.isfinite(n):
        raise ValueError('The reference occupation must be finite and nonnegative')
    env = np.asarray(env, dtype=float)
    if env.shape != (2, 2) or not np.all(np.isfinite(env)):
        raise ValueError('The environment covariance must be a finite 2 by 2 matrix')
    if not np.allclose(env, env.T, rtol=0., atol=1e-12):
        raise ValueError('The environment covariance must be symmetric')
    env = (env+env.T)/2
    nu=np.sqrt(np.linalg.det(env))
    if not np.isfinite(nu) or nu < .5-PHYSICALITY_TOLERANCE:
        raise ArithmeticError(f'Unphysical environment symplectic eigenvalue {nu}')
    values,vectors=np.linalg.eigh(env/nu)
    if values.min() <= 0:
        raise ArithmeticError('The environment covariance must be positive definite')
    t=(vectors*np.sqrt(values))@vectors.T
    if abs(np.linalg.det(t)-1) > 1e-10:
        raise ArithmeticError('The environment purification lost symplectic normalization')
    v=np.zeros((8,8))
    v[:2,:2]=v[4:6,4:6]=(n+.5)*np.eye(2)
    v[:2,4:6]=v[4:6,:2]=np.sqrt(n*(n+1))*dyn.Z
    v[2:4,2:4]=env
    v[6:,6:]=nu*np.eye(2)
    c=np.sqrt(max(0.,nu*nu-.25))*t@dyn.Z
    v[2:4,6:]=c
    v[6:,2:4]=c.T
    return v

def observations(s,v0,n=OCCUPATION):
    balanced=dyn.balanced_propagator(s)
    u=block_diag(balanced,np.eye(4))
    v=u@v0@u.T
    esr=dyn.negativity(reduction(v,[0,2]),[1])
    eer=dyn.negativity(reduction(v,[1,2]),[1])
    total=dyn.negativity(reduction(v,[0,1,2]),[2])
    isr=mutual(v,[2],[0])
    ier=mutual(v,[2],[1])
    irse=mutual(v,[2],[0,1])
    irp=mutual(v,[2],[3])
    cmi_rp_e=conditional(v,[2],[3],[1])
    cmi_re_s=conditional(v,[2],[1],[0])
    cmi_rs_e=conditional(v,[2],[0],[1])
    sp=entropy(reduction(v,[3]))
    return dict(E_SR=esr,E_ER=eer,E_SER=total,pairwise_negativity_sum=esr+eer,
                negativity_difference=total-esr-eer,
                I_RS=isr,I_RE=ier,I_R_SE=irse,I_RP=irp,
                I_RP_given_E=cmi_rp_e,I_RE_given_S=cmi_re_s,I_RS_given_E=cmi_rs_e,
                S_P=sp,S_R=entropy(reduction(v,[2])),
                total_information_identity_error=irse-2*h(n),
                pair_information_identity_error=isr+ier+cmi_rp_e-2*h(n),
                chain_rule_error=isr+cmi_re_s-irse,
                purity_spectrum=dyn.symplectic_eigenvalues(dyn.local_normalize(v)).tolist(),
                entropy_purification=entropy(v))

def beam_splitter(eta):
    if not 0 <= eta <= 1:
        raise ValueError('Beam-splitter transmissivity must be between zero and one')
    a,b=np.sqrt(eta),np.sqrt(1-eta)
    return np.block([[a*np.eye(2),b*np.eye(2)],[-b*np.eye(2),a*np.eye(2)]])

def evaluate(samples=1201,rtol=1e-11,atol=1e-13):
    ns=np.linspace(dyn.n_of_x(dyn.X_LAMBDA),dyn.N_FINAL,samples)
    initial=dyn.prepare(rtol=rtol,atol=atol)
    env=initial[2:,2:]
    v0=purification(env)
    ss=dyn.propagate(dyn.X_LAMBDA,dyn.x_of_n(ns),rtol=rtol,atol=atol)
    rows=[dict(N=float(N),**observations(s,v0)) for N,s in zip(ns,ss)]
    return rows,env,ss[-1]

def verify(rows):
    """Check the physical and information identities on every sampled state."""
    expected_negativity=2*np.arcsinh(np.sqrt(OCCUPATION))
    errors={
        'joint_information':max(abs(row['total_information_identity_error']) for row in rows),
        'purification_information_balance':max(abs(row['pair_information_identity_error']) for row in rows),
        'chain_rule':max(abs(row['chain_rule_error']) for row in rows),
        'reference_purifier_independence':max(abs(row['I_RP']) for row in rows),
        'total_negativity':max(abs(row['E_SER']-expected_negativity) for row in rows),
        'global_purity_spectrum':max(abs(nu-.5) for row in rows for nu in row['purity_spectrum']),
        'conditional_information_lower_bound':max(0., max(-row['I_RP_given_E'] for row in rows)),
        'conditional_information_upper_bound':max(0., max(row['I_RP_given_E']-2*row['S_P'] for row in rows)),
    }
    failures={key:value for key,value in errors.items() if not np.isfinite(value) or value>IDENTITY_TOLERANCE}
    if failures:
        raise ArithmeticError(f'Reference-correlation verification failed: {failures}')
    return {'absolute_tolerance':IDENTITY_TOLERANCE,'maximum_errors':errors,'passed':True}

def main():
    rows,env,final=evaluate()
    tight,_,_=evaluate(samples=2,rtol=2e-12,atol=2e-14)
    checks=verify(rows)
    tight_checks=verify(tight)
    fields=[key for key,value in rows[0].items() if not isinstance(value,list)]
    np.savetxt(ROOT/'reference_correlations.csv',np.array([[row[k] for k in fields] for row in rows]),
               delimiter=',',header=','.join(fields),comments='')
    eta=float(np.linalg.det(final[:2,:2]))
    passive=observations(beam_splitter(eta),purification(env))
    squeeze=np.diag([np.exp(2),np.exp(-2),1.,1.])
    squeezed_passive=observations(beam_splitter(eta)@squeeze,purification(env))
    passive_n1=observations(beam_splitter(.5),purification(.5*np.eye(2),n=1.),n=1.)
    result=dict(parameters=dict(n=OCCUPATION,rtol=1e-11,atol=1e-13,samples=len(rows),N_final=dyn.N_FINAL),
                entropy_covariance=env.tolist(),
                entropy_symplectic_eigenvalue=float(np.sqrt(np.linalg.det(env))),
                h_n=h(OCCUPATION),two_h_n=2*h(OCCUPATION),
                final=rows[-1],initial=rows[0],
                maxima={key:float(max(abs(row[key]) for row in rows)) for key in
                        ['total_information_identity_error','pair_information_identity_error','chain_rule_error','I_RP','entropy_purification']},
                tight_final=tight[-1],
                tight_final_changes={key:float(abs(rows[-1][key]-tight[-1][key])) for key in fields if key!='N'},
                information_balance_bounds=dict(max_I_RP_given_E=float(max(row['I_RP_given_E'] for row in rows)),
                                                twice_environment_entropy=2*rows[-1]['S_P']),
                verification=checks,tight_verification=tight_checks,
                passive_beam_splitter_same_input=dict(transmissivity=eta,**passive),
                passive_beam_splitter_after_system_squeeze=dict(transmissivity=eta,squeeze_parameter=2.,**squeezed_passive),
                passive_beam_splitter_n1_vacuum=dict(n=1.,transmissivity=.5,**passive_n1))
    (ROOT/'reference_correlations_results.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))

if __name__=='__main__':main()

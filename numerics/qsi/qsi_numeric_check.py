"""Evaluate stochastic-inflation channels and scalar-approximation benchmarks.

Hubble units H=1 are used. Inputs obey the positive patch-Hamiltonian energy
constraint. The script evaluates entanglement-breaking and accuracy times,
a coherent Gaussian witness, and stationary-rms and accumulated-noise
normalizations for the Wasserstein error.
"""
from pathlib import Path
import json
import numpy as np
from scipy.linalg import expm, solve_continuous_lyapunov
from scipy.optimize import brentq
from scipy.special import hankel1

ROOT = Path(__file__).resolve().parent
MU = .2
SIGMA_C = .1
N_MAX = 15.
ETA_W = 1e-3
ETA_N = 1e-2
OMEGA = np.array([[0., 1.], [-1., 0.]])
OMEGA4 = np.kron(np.eye(2), OMEGA)


class QSI:
    def __init__(self, mu=MU, sigma_c=SIGMA_C):
        self.mu = float(mu)
        self.sigma_c = float(sigma_c)
        self.A = np.array([[0., 1.], [-mu**2, -3.]])
        self.ls, self.lf = (-3. + np.sqrt(9.-4.*mu**2))/2., (-3. - np.sqrt(9.-4.*mu**2))/2.
        self.ell_s = np.array([-self.lf, 1.])/(self.ls-self.lf)
        self.ell_f = np.array([self.ls, -1.])/(self.ls-self.lf)
        self.SH = np.diag([mu**-.5, mu**.5])
        self.SHi = np.diag([mu**.5, mu**-.5])
        nu = np.sqrt(2.25-mu**2)
        pref = np.sqrt(np.pi)/2*np.exp(1j*np.pi*(2*nu+1)/4)
        phi = pref*hankel1(nu,sigma_c)
        pi = -pref*(sigma_c*hankel1(nu-1,sigma_c)+(1.5-nu)*hankel1(nu,sigma_c))
        self.D = 3*np.array([[abs(phi)**2, (phi.conjugate()*pi).real],
                             [(phi.conjugate()*pi).real, abs(pi)**2]])
        self.stationary = solve_continuous_lyapunov(self.A,-self.D)
        self.Vinf = mu*self.stationary[0,0]
        self.cs = np.sqrt(mu)*self.ell_s
        self.Ds = self.cs@self.D@self.cs
        self.b = mu*(self.ell_f@self.D@self.ell_f)/(-2*self.lf*self.Vinf)

    def channel(self,N):
        X=expm(self.A*N)
        Y=self.stationary-X@self.stationary@X.T
        return X,(Y+Y.T)/2

    def eb_gap(self,N):
        X,Y=self.channel(N)
        return np.sqrt(max(0.,np.linalg.det(Y)))-(1+np.exp(-3*N))/2

    def eb_time(self):
        return brentq(self.eb_gap,0.,2.,xtol=1e-13)

    def negativity(self,N,n=1.):
        X,Y=self.channel(N)
        X=self.SHi@X@self.SH
        Y=self.SHi@Y@self.SHi.T
        v=n+.5
        C=np.sqrt(n*(n+1))*X@np.diag([1.,-1.])
        V=np.block([[v*X@X.T+Y,C],[C.T,v*np.eye(2)]])
        pt=np.diag([1.,1.,1.,-1.])
        L=np.linalg.cholesky(pt@V@pt)
        eig=np.linalg.eigvalsh(1j*L.T@OMEGA4@L)
        nu=np.min(np.abs(eig))
        return max(0.,-np.log(2*nu))

    def a(self,n):
        row=self.ell_f@self.SH
        return (2*n+1)*self.mu*(row@row)/self.Vinf

    def upper_squared(self,N,n=1.,normalization="stationary"):
        value=self.b+(self.a(n)-self.b)*np.exp(2*self.lf*N)
        if normalization=="noise":
            if N==0:
                return np.inf
            _,Y=self.channel(N)
            value*=self.Vinf/(self.mu*Y[0,0])
        return value

    def accuracy_time(self,n=1.,normalization="stationary",eta=ETA_W,Nmax=N_MAX):
        assert self.a(n)>self.b # The tested bounds decrease on this benchmark.
        if self.upper_squared(Nmax,n,normalization)>eta**2:
            return np.inf
        if normalization=="stationary" and self.a(n)<=eta**2:
            return 0.
        if normalization=="stationary":
            return np.log((eta**2-self.b)/(self.a(n)-self.b))/(2*self.lf)
        return brentq(lambda N:self.upper_squared(N,n,normalization)-eta**2,1e-8,Nmax,xtol=1e-12)

    def coherent_error(self,N,n=10.):
        X,Y=self.channel(N)
        rex=np.sqrt(self.mu)*X[0]@self.SH
        rs=np.exp(self.ls*N)*np.sqrt(self.mu)*self.ell_s@self.SH
        delta=rex-rs
        d=np.sqrt(2*n)*delta/np.linalg.norm(delta)
        vx=.5*(rex@rex)+self.mu*Y[0,0]
        vs=.5*(rs@rs)+self.Ds*(-np.expm1(2*self.ls*N))/(-2*self.ls)
        w2sq=(delta@d)**2+(np.sqrt(vx)-np.sqrt(vs))**2
        return dict(normalized_error=float(np.sqrt(w2sq/self.Vinf)),
                    input_mean=d.tolist(),input_covariance=(.5*np.eye(2)).tolist(),
                    exact_variance=float(vx),approximate_variance=float(vs))


def main():
    q=QSI()
    neb=q.eb_time()
    ntmsv=brentq(lambda N:q.negativity(N)-ETA_N,0.,neb,xtol=1e-13)
    acc=q.accuracy_time()
    acc_noise=q.accuracy_time(normalization="noise")
    probe=q.coherent_error(neb)
    data=dict(parameters=dict(mu=MU,sigma_c=SIGMA_C,n=1.,Nmax=N_MAX,eta_W=ETA_W,eta_N=ETA_N),
              drift=q.A.tolist(),diffusion=q.D.tolist(),
              det_D=float(np.linalg.det(q.D)),
              slow_exponent=float(q.ls),fast_exponent=float(q.lf),
              stationary_variance=float(q.Vinf),
              a_n1=float(q.a(1)),b=float(q.b),
              N_EB=float(neb),N_TMSV=float(ntmsv),
              N_acc_stationary=float(acc),N_acc_noise=float(acc_noise),
              coherent_n10_at_EB=probe,
              EB_equation_residual=float(q.eb_gap(neb)),
              TMSV_threshold_residual=float(q.negativity(ntmsv)-ETA_N),
              n1_upper_at_EB=float(np.sqrt(q.upper_squared(neb))),
              n10_upper_at_EB=float(np.sqrt(q.upper_squared(neb,10))),
              checks=dict(accuracy_before_EB=bool(acc<neb),
                          noise_accuracy_after_EB=bool(acc_noise>neb),
                          n10_probe_above_tolerance=bool(probe["normalized_error"]>ETA_W),
                          det_D_close_to_9_over_4=bool(abs(np.linalg.det(q.D)-2.25)<1e-10)))
    (ROOT/"qsi_numeric_results.json").write_text(json.dumps(data,indent=2)+"\n")
    ns=np.unique(np.r_[np.linspace(.001,5,1001),[acc,acc_noise,neb,ntmsv]])
    rows=np.array([[N,np.sqrt(q.upper_squared(N)),np.sqrt(q.upper_squared(N,normalization="noise")),
                    q.negativity(N),q.eb_gap(N)] for N in ns])
    np.savetxt(ROOT/"qsi_numeric_data.csv",rows,delimiter=",",
               header="N,U_stationary_n1,U_noise_n1,TMSV_log_negativity_n1,EB_gap",comments="")
    print(json.dumps(data,indent=2))

if __name__=="__main__":
    main()

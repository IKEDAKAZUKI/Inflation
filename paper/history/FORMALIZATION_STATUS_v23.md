# Formalization status — Review v23

**Full-paper formalization is not complete.** The current acceptance matrix is
`paper/REVIEW_V23_ACCEPTANCE.json`, corresponding to the attached external review
v15. The prior v22 status and exact 1090-target audit baseline are preserved in
`paper/history/`. No earlier verified mathematical result is withdrawn.

## Starting point, source and publication boundary

The base is `dde6e80f5d5d181b6961c46ec7458761062b6762` on
`formalize/unified-manuscript`, with successful exact-head hosted run #33. That
success is baseline evidence, not evidence for new v23 code. This release recovers
unpublished work left by the interrupted attempt, inspects its actual definitions,
adds new operator/moment and physical-family connections, and verifies the combined
source before publication. The recovery is not a new claim of a prior push.

The canonical manuscript, requested Drive source snapshot, bibliography,
Lean/mathlib pins and Actions workflow are unchanged. In particular, the physical
mass convention stays m2 = bare^2 + r^2. The Gaussian matrix clock T_G is NOT
renamed the operator entanglement-breaking clock N_EB.

## 1. Concrete bounded MS family (A01, A02)

`MS/UniformParameterBounds.lean` proves the actual matrix norm estimates

    norm(G0) = 1,
    norm(G1(r)) <= 1 + abs(r),
    norm(G2(m2)) = abs(m2),
    msFastConstant(r) <= 1 + abs(r)/2.

For abs(r)<=R, abs(bare)<=M, R,M>=0, ell>0, put B=M^2+R^2,
Fbar=1+R/2, Pbar=Fbar(2+R), cbar=2 Fbar+B/ell and Abar=Pbar+B.
The original `msUVData` primitive, rotated kernels and raw frame are preserved.
A cK-monotonicity theorem weakens only the multiplier constant, yielding one
common UVHypotheses instance and epsUV(t)<=Abar/t for t>=ell.

Finite raw coefficient integrability and a common integral bound are derived,
not assumed. The family construction uses the proved coarse bound

    integral_[l,b] norm(G_p(t)) dt
      <= (b-l) [1+(1+R)/l+B/l^2].

`MS/UniformLogMass.lean` additionally proves the sharper proposed expression

    integral_[l,b] norm(G_p(t)) dt
      <= (b-l)+(1+R)log(b/l)+B(1/l-1/b),

including nonnegativity, finite integrability, the envelope antiderivative and
set/interval-integral conversion. The two bounds are distinguished; the family
proof does not claim to use the sharper constant when it uses the coarse one.
Either bound is a statement about the actual raw generator, not an unproved norm
bound on its solution.

`Paper/ConcreteUniformMS.lean` instantiates the v22 generic local-L1 theorem with
these actual physical inputs and constructs a single normalized global family W.
It identifies independently specified raw positive-frequency BD modes with this
same family using normalized AC uniqueness and global raw-boundary uniqueness.
The state/fixed-environment bounds have a common cutoff and constants for every
family parameter and final time in a positive compact interval, with explicit
uniform-convergence quantifiers. No pointwise-convergence-plus-compactness shortcut
or uniform positive lower bound on nonzero abs(r) is used.

## 2. Actual retained BD environment, uniformly (A03)

`Persistent/UniformRetainedEnvironment.lean` derives, for the same pure joint
covariance and common K and cutoff,

    0 <= nu_E,p(t)-1/2 <= K^2/t^2,
    abs(nu_E,p(t exp(T_p))-nu_E,p(t)) <= 2 K^2/t^2.

Here T_p=2 pi/abs(r_p); only t exp(T_p)>=t is used. This does not assert a
uniformly bounded period. Finite-interval response bounds are obtained from the
proved raw coefficient mass and actual propagation, not postulated.

With a common response bound Mt, response-difference constant C and
Q=1/2+K^2/b^2, the physical retained noise satisfies

    abs(Delta y) <= Q C Abar/t + 2(1+Mt)K^2/t^2,
    abs(Delta detY) <= 2 Q^2(1+Mt) C Abar/t
                       + 4 Q(1+Mt)^2 K^2/t^2.

`Paper/ConcreteUniformRetainedMS.lean` discharges the analytic premises for the
bounded physical MS family and exports state and retained-noise estimates on
ONE constructed W together with independent BD modes N, exact covariance
preparation-surface transport, and covariance-level CP for the actual retained
entropy block. `PaperSpecV23.originalConcreteMSFamily_checked` states the final
bounds explicitly using modeCovariance(N_p(x)) and modeEnvironment(N_p,t) at BOTH
preparation times. No identity VE(t exp(T))=VE(t) is assumed, and a finite covariance
CP matrix is not called a constructed normal CPTP map.

## 3. Actual infinite-dimensional TMSV input and its PT domain (A05/A07/A08)

`Bosonic/FockTrace.lean` uses the actual Hilbert space `lp (fun _ : N x N => C) 2`
and its continuous linear operators. Kets, rank-one operators and matrix units
are concrete Hilbert objects. The trace-class criterion is summability of the
canonical-basis diagonal of the ACTUAL CFC absolute value sqrt(T* T), and the
trace norm is the corresponding sum. These are not finite matrices or assigned
closed formulas in the Schmidt coefficients.

For absolutely summable nonnegative weights, the weighted-permutation operator
is constructed by a convergent operator series. Its CFC absolute value is proved
to equal the positive diagonal operator by uniqueness of the positive square
root. This establishes the trace-class criterion and exact norm for the operators
used here. Rank-one density operators are handled by positivity and Hilbert
Parseval. General basis independence, the Banach trace-class normed space and
its entire operator ideal API are NOT claimed to have been constructed.

The source input is genuinely

    lambda=sqrt(n/(n+1)), c_k=sqrt(1-lambda^2) lambda^k,
    psi=sum_k c_k |k,k>, rho=|psi><psi|, n>0.

The infinite Hilbert series has norm one and rho is positive, trace-class, trace
one and trace norm one. `Bosonic/TMSVMoments.lean` proves the two local number
expectations equal n as convergent spectral diagonal sums of THIS density
operator, rather than assigning them from a finite covariance matrix.

Partial transpose is a matrix-coefficient relation with a separately proved
domain, not a globally trace-norm-bounded linear map. The constructed TMSV PT is
a summable weighted swap, is self-adjoint and trace one, and has exact trace norm

    norm_1(rho^Gamma) = (1+lambda)/(1-lambda).

An actual antisymmetric two-ket vector has a negative quadratic expectation for
lambda>0, proving nonpositivity. The natural-log input negativity is positive.
Polynomially weighted diagonals of the actual |rho^Gamma| are also summable;
ordinary trace-class membership alone is not used to infer unbounded moments.

The finite vectors psi_K=sum_(k<K)c_k|k,k> are NOT renormalized. For the actual
rank-one rho_K and its proved partial transpose,

    trace(rho_K)=1-lambda^(2K),
    norm_1(rho^Gamma-rho_K^Gamma)
      = [(1+lambda)/(1-lambda)] [2lambda^K-lambda^(2K)]
      <= 2[(1+lambda)/(1-lambda)]lambda^K.

The operator difference is trace-class and the trace-norm error tends to zero.
This is proved on the specific domain, never by assuming that partial transpose
is continuous on all trace-class operators.

`Bosonic/TMSVDomain.lean` also embeds maximally entangled finite-rank states of
every dimension d in the infinite two-mode space, with input trace norm 1 and PT
trace norm d. The independent `noGlobalBoundedPT_checked` rules out a common
trace-norm bound even on those positive trace-one states.

`PaperSpecV23.originalTMSVInput_checked` independently spells out the infinite
Schmidt series, actual rank-one state, spectral moments, self-adjoint trace-one
NPT operator, weighted domain and unnormalized finite-rank truncations. This is
an INPUT theorem. It does not prove the corresponding statements for the output
of an as-yet-unconstructed arbitrary normal Gaussian channel.

## 4. Remaining source obligations

- A04: finite entrywise expansion of the actual dressed MS kernels into the
  complex frequencies controlled by the already proved sharp scalar theorem.
- A05/A06/A08/A09: general trace-class structure/basis independence, actual Weyl
  operators and Gaussian state/POVM realization, normal CPTP channels and their
  tensor extensions, contraction on self-adjoint trace-class operators, output
  PT characteristic-function/moment/covariance bridges, and all-reference EB
  using the trace-norm closed convex hull of product states. Only after these
  connections may matrix T_G be identified with operator N_EB. Neither output
  negativity values nor the general symplectic-eigenvalue formula are certified
  by the input construction.
- A10: integer-order Hankel continuation through source order 1 and shifted
  order 0, preserving the actual certified noninteger benchmark and open chart.
- A11: finite-turn action, connection/Hessian, turn/entropy mass and smooth
  local-to-global completion with jets. Positive-half-line ODE gluing is not
  this geometric claim.
- A12: actual ODE residual/enclosure theorem and certificates for every reported
  root/count/uniqueness, full-interval purity, onset, probe, output negativity
  and figure value. Existing canonical Hankel interval certificates remain
  valid but do not certify all numerical claims.

## 5. Verification, provenance and cost

This release adds 110 named lemmas/theorems in eight production/integration
modules and one independent specification module. All 1090 baseline audit
targets are retained; the fixed manifest contains 1200. All 185 project modules
are rooted, 187 Lean source files enter the proof-escape check, and 67 regression
and integrity tests execute through the unchanged gates. There are 179 canonical
equation labels and 166 registered claims. These counts are not paper completion
percentages. Textual mutation tests supplement, not replace, independent Lean
specifications and the complete kernel axiom audit.

The full release verifier records exact source fingerprints, raw results and
logs in `verification/review-v23-release/RESULT.json`. Publication requires
`passed=true`, `source_unchanged=true`, every target in the fixed audit and only
propext, Classical.choice and Quot.sound. Prior individual builds and editor
diagnostics alone are not the final release result. Mathlib cache reuse is not
a claim that all dependencies were rebuilt from source.

Canonical manuscript SHA256:
`1b9fa81649b3823ca70ec3594360074f25dc40699ba4369c2700b69f47fd7521`.
Requested Drive snapshot SHA256:
`9067ea64cdd2518049ec2b4a5eb4a3a293bc74f1316d77720c0cd568df3917cd`.
Bibliography, Lean/mathlib pins and workflow bytes are unchanged.

Ordinary pushes do not trigger Actions. The existing single Ubuntu job, exact
head checkout, project-only build cache, concurrency cancellation, full gates
and 30-minute upper bound are preserved. Changes are batched into one proof and
evidence push after local validation, followed by at most one new exact-head
integration request. Its observed result is recorded on PR #3, not inferred
from previous run #33 or from the workflow configuration. Billing records are
not accessed. Main is not merged by this update.

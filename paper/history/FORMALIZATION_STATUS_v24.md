# Formalization status — Review v24

**Full-paper formalization is not complete.** This release responds to the
attached external review v16. The current acceptance matrix is
`paper/REVIEW_V24_ACCEPTANCE.json`, with a detailed response in
`paper/REVIEW_V24_RESPONSE.md`. The exact v23 audit baseline and status are
preserved in `paper/history/`. All 1200 earlier audit targets remain.

## Source and scope boundary

The base is `0286d04afca06c0fd1b121e2f59976b5ac6fbc36`, on
`formalize/unified-manuscript`, with successful exact-head hosted run #34.
That run verifies the base, not these new proofs. The requested Drive source was
fetched again and its SHA256 agrees with the registered source snapshot:
`9067ea64cdd2518049ec2b4a5eb4a3a293bc74f1316d77720c0cd568df3917cd`.
The canonical manuscript SHA256 remains
`1b9fa81649b3823ca70ec3594360074f25dc40699ba4369c2700b69f47fd7521`.
The canonical manuscript, requested snapshot, bibliography, Lean/mathlib pins
and Actions workflow are unchanged.

The new operator results go beyond the input-only v23 release: actual normal
unitary channels, an actual local phase channel for every reference index type,
and its source TMSV output, PT, covariance and both cutoff limits are constructed.
**This is a unitary/phase specialization, not a proof for arbitrary noisy
Gaussian channels.** Neither generic MS symplectic implementability, partial
trace/thermal-environment realization, nor full all-reference EB is hidden as a
field in a source theorem. Matrix T_G remains distinct from operator N_EB.

## 1. A safe actual trace-class domain and basis independence

`Bosonic/TraceDomain.lean` introduces

    FockTraceClass iota = { T : FockOperator iota // IsFockTraceClass T }.

The typed traceNorm requires this certificate. The raw `fockTraceNorm` is kept
for compatibility with earlier domain-correct statements; it is NOT promoted to
a Norm instance on all bounded operators. On the infinite Fock identity,

    not IsFockTraceClass I,     fockTraceNorm I = 0,
    extendedFockTraceNorm I = infinity.

The extended selector uses an ENNReal sum of nonnegative diagonals of the ACTUAL
CFC absolute value |T| = sqrt(T* T). It is finite exactly on the existing
trace-class domain and agrees there with the finite real selector. The identity
regression does not invalidate the old TMSV theorems, which retain the domain.

For a positive operator A and a complete orthonormal basis b,

    <b_j, A b_j> = norm(sqrt(A)b_j)^2.

The actual CFC square root, Hilbert-space Parseval and nonnegative double-sum
interchange prove independence of the extended positive trace from the basis,
INCLUDING divergent sums. Applied to |T|, this proves both trace-class domain
independence and finite trace-norm independence for every complete orthonormal
basis. It is not a finite-dimensional spectral proxy.

Faithfulness is proved on the finite domain: norm_1(T)=0 iff T=0. The proof first
forces every nonnegative |T| diagonal to vanish, then sqrt(|T|) annihilates the
complete Fock basis, and finally T=0. Complex scalar stability and norm scaling
are proved using the actual adjoint and CFC absolute value.

`Bosonic/TraceControl.lean` includes any unit vector in a complete orthonormal
basis and proves positive expectations are bounded by the trace. Consequently
|T| <= norm_1(T) I and **norm(T) <= norm_1(T)** on the trace-class domain. This is
the needed operator/matrix-coefficient limit control, not an assumed continuity
of unbounded quadratures or of partial transpose.

The GENERAL trace-norm triangle inequality, two-sided ideal inequality,
finite-rank density and Banach completeness remain separate obligations. No
NormedAddCommGroup/CompleteSpace instance is asserted without those proofs.
The results above close substantial parts of the general API, not the whole API.

## 2. Actual Jordan decomposition and the negativity sign criterion

`Bosonic/TraceJordan.lean` proves additivity/monotonicity on the positive
trace-class cone. For a self-adjoint trace-class T, its actual CFC positive and
negative parts are trace-class and satisfy

    Tr T = norm_1(T+) - norm_1(T-),
    norm_1(T) = norm_1(T+) + norm_1(T-).

For Tr T=1 this yields norm_1(T)>=1, norm_1(T)=1 iff T>=0, and

    log(norm_1(T)) = 0 iff T>=0,
    log(norm_1(T)) > 0 iff T is not positive.

The logarithm is natural. No Gaussian symplectic eigenvalue expression is used
as a definition of the operator trace norm. Applying this to a general Gaussian
output still requires constructing that output and its PT domain.

## 3. Actual TMSV cross moments, covariance and oscillator reference energy

`Bosonic/TMSVQuadratures.lean` uses the SAME infinite v23 source vector

    lambda=sqrt(n/(n+1)), c_k=sqrt(1-lambda^2)lambda^k,
    psi=sum_k c_k |k,k>, n>0.

The canonical ladder operators are specified by their actual sparse Fock
coordinate graphs, with separately constructed l2 images. They are not falsely
declared bounded maps. The shifted Hilbert vectors

    L=sum_k sqrt(k+1)c_k |k,k+1>,
    U=sum_k sqrt(k+1)c_k |k+1,k>

are constructed by convergent series. Their squared norms are n+1 and they are
orthogonal. The actual images are a_S psi=lambda L, a_S^* psi=U,
a_R psi=lambda U, a_R^* psi=L. The graph is single-valued and its images are l2.
The weighted convergence is proved before using the nonbounded observables.

The canonical q=(a+a^*)/sqrt(2), p=i(a^*-a)/sqrt(2) images have zero first
moments. The missing cross quadratic form and its literal series are proved:

    <a_S^* psi, a_R psi>
      = sum_k (k+1)c_k c_(k+1) = sqrt(n(n+1)).

All sixteen real quadratic-form covariance entries are computed from actual
Hilbert inner products. `Paper/OperatorSourceBridge.lean` proves that this
matrix is the EXISTING `tmsvCovariance n`, with diagonal blocks (n+1/2)I and
cross blocks sqrt(n(n+1))diag(1,-1). `HasPureFockCovariance` explicitly ties the
same rank-one density operator to the actual vector, normalized state,
quadrature-domain witnesses, zero means and inner-product covariance.

For the source's **isotropic oscillator reference Hamiltonian**,
H_ref=omega(q_S^2+p_S^2)/2, omega>0, the actual quadratic forms give excitation
n omega above omega/2. This is the reference Hamiltonian used in the finite-turn
example, not the instantaneous coupled Hamiltonian. The implementing Gaussian
unitary taking a GENERAL positive h_S to oscillator coordinates is still not
constructed. These results do not assert generic channel moment preservation.

## 4. The two distinct cutoff limits and the closed PT graph

`Bosonic/RankTwoTrace.lean` proves an exact CFC trace norm for u perpendicular v:

    norm_1( |u+v><u+v| - |u><u| )
      = sqrt(norm(v)^4 + 4 norm(u)^2 norm(v)^2).

A positive finite-rank candidate for the ACTUAL square root of T* T is
constructed and checked algebraically. If norm(u+v)=1, the norm is at most
2 norm(v). This argument does not assume the unproved general trace-class
triangle inequality or replace that broader API.

`Bosonic/TMSVCutoff.lean` proves orthogonality of the literal unnormalized
Schmidt cutoff and the discarded vector, whose exact norm is lambda^K. Thus

    norm_1(rho-rho_K) <= 2 lambda^K,
    norm_1(rho^Gamma-rho_K^Gamma)
      = [(1+lambda)/(1-lambda)] [2 lambda^K-lambda^(2K)].

The first bound is new, while the second preserves and reuses the v23 theorem.
Both errors are separately proved to tend to zero. The cutoff has trace
1-lambda^(2K), not 1.

`reference_partial_transpose_two_trace_limits` proves a general closed GRAPH
statement. Given both actual trace-class differences and both independent
trace-norm limits, operator-norm domination supplies two operator limits, and
continuity of their bounded matrix coefficients preserves the PT relation.
There is no globally bounded or continuous partial-transpose map on all trace
class. The v23 counterexample to that map is preserved.

## 5. Constructed normal unitary channels and actual phase-channel outputs

`Bosonic/UnitaryChannels.lean` constructs actual conjugation by a Hilbert-space
linear isometric equivalence U. Its star-algebra map is completely positive at
ALL finite matrix amplifications in mathlib's actual CP operator-algebra sense.
It preserves suprema of operator sets, so in particular the increasing bounded
suprema relevant to normality. The CFC absolute value is transported by positive
square-root uniqueness, and the pulled-back complete basis proves trace-class
membership and trace-norm invariance. Every positive trace-class input has its
trace preserved. `fockUnitaryDensity` therefore acts on arbitrary density inputs,
not just Gaussian ones. This generic theorem takes an ACTUAL Hilbert unitary;
it is not the missing existence theorem for physical symplectic data.

`Bosonic/FockPhases.lean` supplies concrete inhabitants: multiplication by
unit-modulus phases on the infinite Fock Hilbert space. The local system action
on FockSpace(iota x kappa) is constructed for EVERY reference index type kappa,
with unchanged reference matrix indices. No nonsummable operator series is
used to define the bounded unitary. In particular U_z|k,l>=z^k|k,l>, norm(z)=1.

`Bosonic/TMSVPhaseOutput.lean` uses this actual unitary channel on the same input
rho. It derives the transformed ladder graphs, actual output quadrature images
and covariance, and the actual self-adjoint trace-one trace-class NPT output
partial transpose. The output PT norm remains (1+lambda)/(1-lambda), and its
natural-log norm is strictly positive. This is a real operator output, not a
matrix substituted for a channel.

The corresponding response and noise for this concrete family are

    X = [[Re z, -Im z], [Im z, Re z]],   Y=0.

All output quadratic-form entries agree with the literal one-sided matrix
formula whose diagonal blocks are (n+1/2)XX^T and (n+1/2)I, and cross blocks
sqrt(n(n+1))XZ and its transpose. `OperatorSourceBridge` exports that equality
for the same output density.

`Bosonic/TMSVPhaseCutoff.lean` proves both transported cutoff estimates and
both limits. It then invokes the general two-limit graph theorem to derive
that SAME output PT again from finite-cutoff coefficient relations and limits.
This is an actual application, not a conditional interface without a witness.

This closes the concrete number-phase/unitary specialization. Arbitrary noisy
Gaussian channels, the physical coupled MS implementing unitary and partial
trace, general Gaussian POVMs/Weyl characteristics, singular noisy X, and
all-reference EB are **not** proved by specializing them to Y=0. A unitary map
acting on every reference is not an entanglement-breaking construction.

## 6. Actual signed geometric spectral operators

`Bosonic/SignedDiagonal.lean` extends the existing actual matrix-unit operator
series to absolutely summable SIGNED real weights. It proves

    |diag(a_k)| = diag(|a_k|)

using CFC square-root uniqueness, then proves self-adjointness, trace-class
membership, trace, norm and exact norm distance of signed diagonal spectra.
For nu>0 the actual operator

    G_nu = 2/(2nu+1) sum_k [(2nu-1)/(2nu+1)]^k |k><k|

has trace one and trace norm max(1,1/(2nu)). It is positive iff nu>=1/2; below
half it is NOT packaged as a density operator. The logarithmic norm is
max(0,-log(2nu)). The actual two-mode diagonal product is also constructed and
its trace norm and log norm factor/add exactly.

The remaining spectral bridge is the Gaussian characteristic function of
G_nu, Williamson-unitary implementation and characteristic-function uniqueness
identifying a general physical output PT with a conjugated signed product.
The expression above is not relabeled as the negativity of an unconstructed
noisy output. In particular quantum uncertainty is not assumed for an NPT PT.

## 7. Sharp remainder for the original MS matrix kernel

`MS/SharpMatrixTail.lean` closes the actual-kernel remainder by a DIRECT second
matrix integration by parts, an alternative to the review's six-frequency
coordinate expansion. The old `msDressedOscillation`, improper-integral
selector and `msBoundaryTerm` are unchanged. Matrix multiplication order and
the original beam-splitter sign are retained.

Write C(J)=J K_BS-K_BS J and F for the existing fast primitive, K=F'. The actual
finite matrices give K'=-4F. Define F2=K/4-r C(K)/8. Then
F2'=-F+(r/2)C(F). Dressing F2 and dividing by x^2 gives B2 with derivative

    B2' = old differentiated remainder + R2,
    norm(B2(x)) <= Fbar(1+abs(r))/(2x^2),
    norm(R2(x)) <= Fbar(1+abs(r))(2+abs(r))/(2x^3),

where Fbar here denotes the actual `msFastConstant r`. Continuity, absolute
integrability of R2, its inverse-cube integral, the vanishing boundary at
infinity, and uniqueness with the previously constructed R1 integral are
proved. Absolute integrability is used only for differentiated remainders,
never for the original oscillatory 1/x kernel.

For R>=0, abs(r)<=R, xStar>0 and X>0, the independent contract yields

    norm( improperIntegralAtTop(old dressed MS kernel, X)
          + old msBoundaryTerm(r,xStar,X) )
      <= (1+R/2)(R+1)(R+4)/(4X^2).

The coefficient 1/4 is stronger than the review's proposed safe 1/2, and no
upper bound on xStar is needed. The literal six-frequency coefficient identity
is NOT added or assumed; its flag remains false. The scalar theorem remains
unchanged. The actual sharp matrix bound is now a proved result through this
separate direct route, not an open scalar-to-kernel bound premise.

## 8. Remaining full-paper obligations

The general trace-class triangle/ideal/density/completeness API, general
Gaussian/Weyl state and measurement realization, arbitrary noisy normal CPTP
channels and tensor extensions, physical MS symplectic implementation/partial
trace and general h_S reference-energy transformation remain. The generic
noisy output PT/moment/covariance and signed spectral identification must be
connected to those SAME actual channels. The constructed phase family does not
close arbitrary noisy X,Y, including rank-zero and rank-one response cases.

All-reference EB still requires actual weakly normalized POVMs and state-
weighted trace-class integrals, with separability as the trace-norm closed
convex hull of product states. It is not a finite/countable exact mixture
requirement. Establish the threshold-set equality before identifying the
extended-infimum clocks T_G and N_EB. None of these claims is marked complete.

The remaining integer-order Hankel connection through orders 1 and 0,
finite-turn action/connection/Hessian/turn/entropy mass and smooth completion
with jets, actual-generator ODE residual/enclosure certificates, root counts,
full-interval purity and all quoted numerical/figure values remain distinct.
Input/reference cutoff alone does not make a noisy system output finite rank.
All earlier established noninteger Hankel, uniform physical MS/BD, retained
noise, local-L1, source resolvent and probability/Bures results are preserved.

## 9. Independent verification and Actions cost

Fourteen new modules contain 157 new named theorem/lemma audit targets. Seven
independent source-facing contracts check the typed trace domain, actual input
covariance/energy, signed spectral operator, normal unitary channel, arbitrary-
reference phase action, same output with TWO cutoff limits, and the original
sharp matrix remainder. All 1200 old audit targets are retained, for 1357 total.
There are 199 project modules, 201 audited Lean sources, 90 integrity/regression
tests, 179 canonical equation labels and 179 registered claims. Counts are not
completion percentages. Twenty-three new mutation tests supplement, never
replace, the independent Lean specifications and kernel audit.

The full release verifier writes exact source fingerprints, all 12 results and
raw logs under `verification/review-v24-release/`. Publication requires
`passed=true`, `source_unchanged=true`, complete fixed-target audit coverage and
only propext, Classical.choice and Quot.sound. The source bytes are checked
again against the published Git tree. Editor diagnostics alone are not final
release evidence. The incremental project build and reuse of mathlib cache are
not claims of a project-clean or dependency-cold build. Such a project-clean
verification remains necessary before an eventual full-paper completion claim.

The unchanged workflow does not run on ordinary push or synchronize. It keeps
one Ubuntu job, exact-head checkout, project-only and mathlib cache reuse,
concurrency cancellation, every verification gate and a 30-minute cap. The
source and evidence are batched in one non-force push after local validation,
with at most one new exact-head hosted integration request. Its observed result
is recorded on PR #3, not copied from old run #34. Billing records are not
accessed and no monetary amount is inferred from runtimes. Main is not merged.

# Formalization status

## Source identity and completion boundary

This is an in-progress formalization, not a proof of every manuscript claim.
Build success, equation registration, and theorem counts are not completion percentages.

The canonical aligned source remains unchanged at `paper/manuscript/main.tex`,
SHA-256 `1b9fa81649b3823ca70ec3594360074f25dc40699ba4369c2700b69f47fd7521`.
The exact requested Drive source is preserved at
`paper/versions/drive-20260910-manuscript.tex`, SHA-256
`9067ea64cdd2518049ec2b4a5eb4a3a293bc74f1316d77720c0cd568df3917cd`.
It was fetched again for review v15 and its bytes match the preserved version.
`paper/SOURCE_VERSIONS.json` records editorial label correspondence, not a theorem
of mathematical equivalence between versions. The canonical equation registry
retains all 179 equation labels.

## Concrete constant-turn MS and independent BD data

The interaction kernel, conditional oscillatory primitive, remainder bounds and
all UV hypotheses are constructed from concrete MS parameters. The primitive is
`P(X) = -Q(X) - integral_X^infinity E`. Absolute integrability of the oscillatory
coefficient is not assumed. Explicit inverse-scale majorants dominate the tails;
they are not claimed to equal the manuscript's supremum-defined tails.
The physical mass parameter remains `m2 = massRatio^2 + r^2`.

Positive-frequency modes are specified by their differential equation and
boundary normalization, independently of a canonical fundamental matrix or
prescribed covariance. Realification uses mode-first columns `sqrt(2) Re(M)`
and `-sqrt(2) Im(M)`. Existence and uniqueness are separate proved statements.

Review v15 adds `Symplectic/GlobalFundamental`: compatible finite extensions glue
to one Hamiltonian fundamental matrix on the whole positive half-line. Uniqueness
on overlaps proves independence of the local choices. `Paper/GlobalCompletion`
applies this to the actual MS generator, producing one W and one raw boundary
mode for all x > 0. Exact covariance transport holds for every positive pair of
preparation/final scales. Quantitative vacuum-like preparation convergence and
physical mixed-environment Gaussian CP concern that same W. The actual retained
entropy block of the independently specified BD covariance is shown physical
by a principal-submatrix proof, and the same channel CP theorem applies to it. The excluded singular
endpoint x = 0 is not assigned an analytic continuation by this theorem.
`PaperSpecV15.GlobalMSBoundary` contains no pre-supplied F, W or covariance limit.

The prior concrete Theorem 3 covariance/determinant result is retained. Two
explicit preparation subsequences have different response determinants and the
same independently characterized BD covariance limit. Raw response-matrix
convergence is not inferred from cancellation of alternating determinant signs.
The fixed-parameter BD covariance tail is inverse scale.

The complete Theorem 2 and BD proposition are not marked closed: the original
locally integrable coefficients/absolutely continuous solutions, compact-parameter
uniformity and operator-state interpretation remain distinct obligations. The
separate leading oscillatory term with inverse-square remainder is still tracked.

## QSI: actual dynamics, shell diffusion and exact Gaussian threshold

The actual integrated noise equals `Sigma - X(N) Sigma X(N)^T`. Its Lyapunov
covariance and determinant identity are proved. For `0 < mu < 3/2`, the actual
matrix exponential tends to zero and the integrated noise tends to Sigma.
Stationary uncertainty follows by taking the finite-time CP limit, rather than
assuming that an algebraic Lyapunov solution is a physical covariance.
The paper normalization `V_infinity = mu * Sigma_QQ` is unchanged.

`QSI/ShellDiffusion` constructs
`D = 3 [[|phi|^2, Re(conj(phi) pi)], [Re(conj(phi) pi), |pi|^2]]`.
It proves `det D = 9 Im(conj(phi) pi)^2`. A normalized Wronskian derives
`det D = 9/4`, the infinitesimal CP matrix condition, actual finite-time CP and
stationary uncertainty. This is a concrete amplitude-to-diffusion bridge, not a
proof that the paper's Hankel functions satisfy that Wronskian. Their special-
function construction and normalization remain unproved inputs at that boundary.

The actual Gaussian witness is strictly decreasing on nonnegative time. It has
one positive zero in the light-mass regime. The Gaussian EB time set is exactly
`[T, infinity)`, with infimum T. The uniqueness and exact-time-set proofs already
existed in the base source; review v15 includes all of them in the fixed axiom
audit and corrects older status statements that still listed uniqueness as pending.
`PaperSpecV15.ShellQSI` connects these conclusions to normalized mode amplitudes,
without taking diffusion positivity or finite-time CP as premises.

These are Gaussian matrix criteria. Actual normal channels on bosonic Hilbert
space and separability for arbitrary reference systems are not supplied by them.

## Remaining paper-wide obligations

The outstanding layers remain explicit in `paper/CLAIMS.yaml` and `COVERAGE.md`:
actual bosonic states, POVMs, normal channels and all-reference EB semantics;
trace-norm/log-negativity bridges; microscopic Hankel normalization; joint Gaussian
probability laws, genuine Wasserstein couplings and admissible reverse-ordering
witnesses; finite-turn action/metric derivations and preservation of jets under
global completion; validated actual-ODE interval certificates, numerical values
and figure assertions; and the generality/uniformity and sharper-tail obligations
above. Upper-bound failure is not treated as failure of the true stochastic
approximation. Sampled purity values do not establish all-time nonrevival.
Mixed environments are not replaced by pure vacuum.

## Verification and cost policy

The root must reach every production module. Independent specifications, fixed
axiom targets, proof-escape rejection, manuscript/source checks and negative guard
tests are release gates. Only `propext`, `Classical.choice`, and `Quot.sound` are
allowed axiom dependencies. `scripts/verify_release.py` records immutable input
hashes and actual command outcomes. Its build uses the pinned mathlib distribution
cache; it is not a full source rebuild of every dependency.

Ordinary pushes do not launch Actions. Exact-head manual/ready-for-review CI,
cancellation of superseded runs, mathlib cache use and the 20-minute limit are
preserved. The source-version check is part of the existing manuscript-audit program.
Three regression tests reject missing or changed source provenance and confirm
the successful path. The hosted workflow itself is preserved byte-for-byte;
the connection does not grant workflow-file write permission.

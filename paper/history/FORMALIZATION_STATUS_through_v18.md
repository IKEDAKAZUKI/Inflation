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

## Review v18: actual joint probabilities and source accuracy

The current probability layer is stronger than the historical review-v16 scope
below. Eight modules (`JointGaussian`, `InputEnergy`, `GaussianProjections`,
`FiniteNoiseGram`, `OneTimeGaussian`, `TwoTimeGaussian`, `JointLawCovariances`,
`StochasticAccuracy`) connect the actual QSI exponential and noise integral to
actual Gaussian probability measures. Exact and slow bivariate marginals have
the source cross covariance. PSD is proved before applying mathlib's covariance
realization theorem; positive definiteness and distinct observation times are
not required. The Gaussian real laws are genuine one-time marginals.

`qsi_true_discrepancy_le_source_sup` proves the source worst-input/continuous-time
inequality, optimizing over the whole Gaussian energy set, not a finite probe
list. `qsiSlowUpper_sup_eq_endpoint` identifies the continuous upper supremum
exactly. `qsi_stationary_accuracy_from_endpoints` proves genuine source accuracy
and bounds the original ENNReal certified clock using microscopic CP and actual
stationary normalization; `qsi_shell_accuracy_from_endpoints` supplies microscopic
CP from the normalized complex-mode Wronskian bridge. No abstract upper-bound
assumption replaces the probability theorem.

`qsi_source_accuracy_lower_from_coherent` uses an actual admissible source probe
and a genuine Wasserstein mean lower bound. `qsi_review_fixed_time_orderings`
then composes the four explicit rational enclosure obligations at 1/10 and 3/10.
It is conditional on `QSIReviewFixedTimeBounds`. That structure is NOT asserted
to be inhabited for the manuscript Hankel benchmark. No threshold root is
numerically evaluated, and no four diagnostic decimals are labeled certified.
The Gaussian threshold is still T_G, not an all-reference bosonic EB time.

The slow protocol's probability/upper-bound bridge is now derived. The general
leading/matched SDE path-space construction, Bures closed-form equality, concrete
Hankel normalization and four numerical intervals, nonempty source-parameter
open regions, all-reference normal-channel/TMSV semantics, original L1/AC UV
and remaining finite-turn obligations are not closed by this release.
The fifteen current review scopes are in `paper/REVIEW_V18_ACCEPTANCE.json`.
Kernel-build and axiom-audit evidence is fingerprinted by the release verifier;
no build count or equation count is interpreted as a completion percentage.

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

## Retained review v16 foundation (historical scope at that release)

Review v16 addressed the review-v12 package without changing either
manuscript. It adds seven production modules; the model and probability statements
below have deliberately different scopes.

`QSI/SlowResponse` derives the Hamiltonian-normalized response from the existing
matrix exponential and its proved diagonalization. The exact-minus-slow row is
`exp(lambda_f*t) * (lambda_s,-mu)/g`. The normalized fast row is a left eigenvector
of `[[0,mu],[-mu,-3]]`, not of the unscaled physical drift. No second definition
of the existing spectral gap or eigenbasis is introduced.

`QSI/NoiseDeterminant` changes basis in the actual Bochner noise integral, evaluates
each exponential integral, and derives the full finite-time two-scalar formula
for `det(qsiNoise)`. The transformed covariance or its integral identity is not a
hypothesis. The formula holds for every symmetric diffusion parametrized by
`a,b,c` and every real time in the open light-mass regime. Positivity and the
Hankel normalization remain separate from this analytic identity.

`QSI/WassersteinCoupling` defines the extended squared transport cost as the
infimum over all actual probability couplings with the required marginal maps.
It proves finite marginal second moments imply finite cost in every coupling;
the independent product gives nonempty finite-cost coupling data. The mean lower
bound is proved before passing from ENNReal to Real, and specializes to actual
mathlib multivariate Gaussian measures. No Gaussian/Bures expression defines
this transport cost, and singular covariance matrices are not excluded.

`QSI/SynchronousCoupling` constructs an actual joint pushforward measure of two
random variables on the same probability space, proves both marginal maps and
its L2 cost, and derives a genuine transport upper bound. This general coupling
construction does not by itself construct the physical QSI joint Gaussian law.
The Gaussian mean-only results do not assert a prescribed covariance for a
non-PSD matrix; the covariance-realization condition remains indispensable.

`QSI/CoherentProbe` uses EuclideanSpace, proves the vacuum uncertainty relation
and the exact energy budget, and constructs a member of the source input set.
The stacked actual errors are rank one. Cauchy--Schwarz proves one common
maximizing direction for every finite set of observation times, including
repeated times. Actual QSI coherent means give the Gaussian transport mean lower
bound for arbitrary nonnegative marginal variances. Identifying those variances
and constructing the physical joint stochastic law are still separate steps.

`QSI/SlowNoise` starts with the actual exact/reduced response kernels for the same
noise increment. It derives the fast-only noise-difference integral and identifies
the deterministic upper-certificate numerator with `slowUpperSq`, using the source
coefficients. This is not yet the proof that a constructed QSI joint coupling has
that numerator as its cost. V is an explicit normalization; its source value
remains `mu * Sigma_infinity[0,0]`.

`QSI/AccuracyClock` defines the certified clock with values in ENNReal and proves
its equivalence with the source suffix-supremum condition. The empty-set value is
infinity. The zero-clock and interior logarithmic-clock statements concern this
infimum, not merely substitution into an exponential. Endpoint inclusion is
retained. A true-error lower witness excludes earlier candidates only together
with a true-error-to-upper-bound inequality. Generic strict finite-time regions
are open without an assumption of continuity of a hitting time.

The review's four rational-time numerical inequalities are not certified by this
release. Neither opposite physical ordering nor nonempty physical open regions
are promoted to closed claims. The full Bures formula, quoted numerical values,
actual Hankel enclosures, all-reference operator EB and finite-turn obligations
are retained. See `paper/REVIEW_V16_ACCEPTANCE.json` for all fifteen review items.

## Remaining paper-wide obligations

The outstanding layers remain explicit in `paper/CLAIMS.yaml` and `COVERAGE.md`:
actual bosonic states, POVMs, normal channels and all-reference EB semantics;
trace-norm/log-negativity bridges; microscopic Hankel normalization; actual joint
QSI Gaussian probability laws with cross covariance, their synchronous-coupling
upper bound, and interval-certified reverse-ordering witnesses; finite-turn action/metric derivations and preservation of jets under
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

The review-v16 remaining-work lists above are historical wherever they discuss
the physical slow-protocol joint law and its genuine upper-bound bridge; those
two items are superseded by the current review-v18 section and acceptance file.
Other remaining obligations are unchanged.

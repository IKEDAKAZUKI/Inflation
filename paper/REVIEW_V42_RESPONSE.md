# Review v42 — original all-rank output moments and signed Gaussian characteristics

## Provenance and preserved work

The published parent is `3d5b5782606b019e7c29561924447e884dee36fa` (v41).
The supplied external review is v31, archive SHA-256
`b3ec4b1ee4fb8b78e70b161c9a286dad856096eca33e8a277924f37d94f6a860`.
The freshly downloaded original Drive manuscript still has SHA-256
`9067ea64cdd2518049ec2b4a5eb4a3a293bc74f1316d77720c0cd568df3917cd`.
The manuscript, dependency pins, workflows, and all previous mathematical
modules and guard suites are unchanged. There are 3,002 byte-protected parent
files. The five mutable parent files are the import root, README, status page,
and the two additive audit-integration scripts.

An unpublished interrupted v42 draft was present on the authorized workstation.
Its source and both successful and failed development records were copied into
`verification/review-v42-recovery/original/`, with a file-by-file SHA-256 snapshot.
That original worktree remains untouched. The current isolated worktree repaired
the original Weyl moment/domain failures, freshly checked the recovered signed
and transpose proofs, and added the original all-rank moment and regression units.

The v40 sharp rank-one PVM and same-channel integrals, literal Theorem 1,
all-rank operator zero test, and the v41 general positive h_S preparation and
finite excitation budget are preserved. Theorem 2 retains its covariance scope.

## M1–M3 — the original mixed-output moment law

The central new theorem is `actual_gaussian_all_rank_moment_law`. Given the
original actual CPTP channel C, its unrestricted complex trace-class Gaussian
Weyl law with original X,Y, and the paper's physical Gaussian data, it proves
`HasJointMomentLaw C X Y` on every finite-energy mixed system-reference input.
The input may be non-Gaussian, entangled with the reference, and have nonzero
means. The centered-channel convention is exactly the original X,Y Weyl law.
The conclusions include finite energy of the same actual output and all its
intrinsic means and covariance entries, including system-reference cross terms.
There is no determinant/rank restriction and no assumed output-domain witness.

The proof uses the nonnegative bounded-characteristic quantity

    2 (1 - Re chi_rho(t a)) / t^2
      = || (W(t a)-I) sqrt(rho) / t ||_HS^2.

The input energy domain supplies the original Weyl derivative on every Fock
column. A dominated summation argument gives its exact second-quotient limit.
The Gaussian characteristic factor then gives the same original output's finite
quotient limits without constructing a regularized sequence of outputs.

For the output, differentiation is first performed against original finite
number-basis test vectors. Finite row sums of the same CFC square root are bounded
by the quotient limit. Their summability constructs Hilbert--Schmidt quadrature
images and membership in the original coefficient graph for every Fock vector.
This supplies the output finite-energy domain. First derivatives identify the
actual means; real polarization identifies all raw second moments and hence the
centered intrinsic covariance. The original spectral number sum is also proved.

This is an alternative realization of the bounded-cosine strategy proposed in
M1–M2. It constructs the same original coefficient graph directly from square-root
rows. A separate global equality between every position-PVM maximal spectral
domain and every coefficient domain is not claimed. The existing sharp PVM is
preserved. M3's original mixed-output moment goal is fully proved.

The original raw TMSV output and the same raw C acting on the v41 h_S-prepared
TMSV both receive their full moment laws and exact spectral energies. The exact
PT-threshold necessity now also has a direct proof from the original output
moments. The earlier v40 isotropic-postprocessing proof remains unchanged.
No convergence of unbounded output moments is assumed or used.

## S1 — original signed spectral Gaussian operators

For every nu > 0, the pre-existing infinite number-basis `signedGaussianOperator`
now has the original Weyl characteristic exp(-nu ||xi||^2/2). The proof uses the
actual coherent trace-class resolution and its absolutely integrable Gaussian
kernel. The same spectral weights and trace norm are retained.

The branch 0 < nu < 1/2 keeps its alternating-sign spectrum. Its trace is one,
it is not positive, and its trace norm is 1/(2 nu). These facts and its Gaussian
characteristic are proved together. The tensor pair similarly has its original
two-factor characteristic for all positive parameters. Characteristic uniqueness
identifies a trace-class operator with this diagonal characteristic as the same
signed pair, so its existing exact logarithmic trace norm applies legitimately.

The last result identifies an operator already having the diagonal characteristic.
Identification of an arbitrary actual physical output PT after a general
Williamson transformation remains the distinct W2 obligation.

## S2 — bounded characteristic of the same actual partial transpose

Finite number-basis compression converges in the original trace norm for every
trace-class operator. The finite matrix PT identity is passed to two separate
limits, one for rho and one for its already trace-class PT T. This proves the
bounded tensor-observable identity and the original reference-momentum reversal
of the Weyl characteristic. No globally bounded PT map on trace class is used.

The theorem is applied to the original channel's constructed source output and
its own PT, and then to its actual X,Y Gaussian law. Positivity of PT, Gaussian
output moments, and an output energy hypothesis are unnecessary for this bounded
identity. The same physical objects used by the original diagnostic are retained.

## W1 and explicit singular-noise regressions

For every actual finite-energy two-mode density, its original quantum uncertainty
matrix is positive semidefinite. A real covariance null vector would give a null
vector of this complex matrix; its imaginary part would then place that vector
in the kernel of the canonical symplectic form. The latter kernel is trivial.
This proves strict positivity of the original real covariance.

Reference momentum reversal is an invertible real congruence. The reversed real
covariance is therefore positive definite and has the same positive determinant.
Applied after the all-rank output-domain construction, these conclusions hold for
the same original raw and general h_S-prepared Gaussian outputs, including
singular added noise. They do not imply positivity of the PT operator.

A new explicit nonlocal QND shear is constructed as a finite word in actual
one-mode shears and passive mixers. It sends p_S to p_S-r q_E and p_E to p_E-r q_S
while preserving q_S,q_E. With the actual number vacuum as environment, the same
unitary dilation gives an all-reference channel with X=I and
Y=diag(0,r^2/2). Its unrestricted Weyl law is proved. Every r is admitted; r != 0
has genuinely nonzero singular noise. This is an actual dilation, without a
regularization limit or an assumed implementing unitary.

Five constructed regression types receive the new mixed-output moment law:
identity/zero noise, sharp rank-one response, nonzero rank-one added noise, vacuum
reset, and quantum-limited phase conjugation. For r=1, the same singular-noise
source output is NPT for every n > 0, while its real reversed covariance is
positive definite. This explicitly separates real covariance positivity from PPT.
The QND word is a constructed nonlocal family; a general Sp(4,R) implementation
is still a separate construction.

## Verification contract

There are 22 new Lean modules, 33 independently stated original-source
propositions, and 276 new named audit declarations. All 3,620 old targets remain,
giving 3,896 targets in 14 fixed generations. Definitions and helper lemmas are
included in these counts; they are not paper-completion percentages.

Every one of the 44 previous guard suites is retained, with three additional
suites for the new audit, frozen source contracts, and literal original scope.
Adversarial tests cover output-domain and rank assumptions, substitution of a
regularized output, removal of the signed subvacuum branch, PT positivity or
global-boundedness substitutions, finite-vector restrictions, missing/duplicate
suite selections, and missing/truncated/duplicate/unapproved audit records.

The release verifier freshly compiles all 22 new modules, performs the full
`lake build`, executes all 47 guard suites, checks all 14 audit generations, and
fingerprints source and pinned dependency inputs before and after. Successful
release evidence requires its completed immutable exact-source receipt and
hosted CI at the same published head. Kernel compilation and dependency auditing
are not replay through an independent alternative kernel.

The publication protocol uses one non-force push and one matching-head Lean CI
request after the completed local verification. Workflows, pins and cache policy
are unchanged; main and repository visibility are unchanged.

## Remaining original scope

`full_paper_complete` remains false. W2 requires the general two-mode symplectic
implementer, the original PT's actual signed Williamson identification, and the
quantitative logarithmic-negativity formula. MS1 requires the same original MS
fundamental/two-time Hilbert dynamics, original BD and finite-surface densities,
and their retained entropy marginal. The remaining maximal domains, integer
Hankel continuation, full finite-turn action/geometry/jets, and original
whole-interval ODE/root/purity-value/figure certificates also remain distinct.

The all-rank original mixed-output moment law, signed characteristic, separate
actual PT characteristic, and real positive covariance geometry are closed proof
units and should be preserved in subsequent work.

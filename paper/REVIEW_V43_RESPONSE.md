# v43 response to external review v32

The source baseline is `06931740cbb4e594e249d26fd3deb12cb36a8b2a`.
The fetched Drive manuscript is byte-identical to the fixed September 10 source,
SHA-256 `9067ea64cdd2518049ec2b4a5eb4a3a293bc74f1316d77720c0cd568df3917cd`.
The release adds 29 rooted modules, 46 independently stated propositions and
351 selected audit declarations. The prior 3896 audit targets and 47 guard
suites remain intact. The additive audit has 4247 targets and 50 guard suites.
These counts describe validation scope. They do not measure paper completion.

## A. Original arbitrary Sp(4,R) implementation

`original_finite_factorization` exhaustively selects a chart from 0, 1 and -1.
It proves invertibility of the selected q/p block and symmetry of both shear
ratios. `exists_original_two_mode_implementer` assembles actual local phase,
coordinate, and cross-shear Hilbert unitaries. Its only inputs are the original
interleaved real matrix and its symplecticity. Negative GL(2,R) pivots and
singular original response blocks are included.

`original_two_mode_weyl` acts on every Fock vector. Conjugation of every complex
trace-class operator is independent of the implementing phase. A common
pointwise frame gives exact two-time composition and identity. Strong
continuity of that selected frame and a Schrödinger-generator domain remain
separate proof obligations.

## B. The same original partial transpose

`original_two_mode_williamson` constructs a decomposition of every real positive
definite 4 by 4 covariance. The proof uses the positive matrix square root,
skew planes and their invariant complement. Coincident positive frequencies
are included. `williamson_smallest_frequency` identifies the smaller frequency
with the invariant square-root expression of the original covariance.

`actual_trace_class_williamson` constructs the actual Hilbert implementer,
conjugates the same supplied trace-class operator by its inverse, and identifies
that operator with the signed Gaussian pair using its proved characteristic
function. Unitary trace-norm invariance transfers the exact norm.

`original_source_pt_williamson` applies this chain to the existing
`C.sourceTMSVOutputPT n hn`. Positive original density yields symplectic
frequencies at least one half and determinant at least one sixteenth. The real
reference-momentum reversal preserves the determinant. Hence the two reversed
frequencies have product at least one quarter. The actual logarithmic norm is
therefore `max 0 (-log (2 * smallestSymplecticFrequency V_PT))`.

`actual_gaussian_source_log_negativity_formula` states the full invariant
square-root formula for the same source-output partial transpose.
`actual_hamiltonian_source_log_negativity` retains the original general positive
input Hamiltonian preparation. Neither theorem assumes output moments, an
output spectrum, a supplied diagonalizer, positive PT, or invertible response
or noise. The original all-rank v42 proofs remain byte-preserved.

`actual_gaussian_density_purity` proves membership of the square in trace class
and computes the actual operator trace as `1 / (4 * sqrt (det V))`.
`actual_gaussian_source_purity` specializes this to the original output.
The proof first sums the squared signed spectral weights, then transfers the
square and its trace through the actual unitary algebra equivalence.
Identity action, repeated frequencies, the vacuum edge, and the original
nonzero singular-noise family have exact Lean regression theorems.

## C. Original dynamics, densities and retained entropy

`msHilbertFrame` is built from the existing `msCanonicalW` on its proved MS tail
domain. `msHilbertPropagator` implements the original two-time fundamental
matrix with exact composition. Actual BD and finite-surface densities have
proved finite energy and all original covariance entries. The positive-frequency
boundary theorem identifies the covariance of the actual constructed density.
The same BD and finite-surface densities are transported exactly.

The retained entropy density is the actual marginal of the same reference
state at preparation time. Its finite energy and Gaussian characteristic are
proved. `ms_original_gaussian_replacement_law` gives the original full-input
Weyl law with X equal to A and Y equal to B Sigma_E B^T. The actual pure-vacuum
environment channel has its corresponding all-input law. The TMSV external
reference remains separate from the retained entropy mode.

`original_global_uv_hilbert` starts from the original locally-L1 UV hypotheses.
It constructs the normalized raw fundamental matrix on the whole positive
half-line, actual Hilbert frame, exact two-time composition, actual reference
and finite-surface density moments, and finite-energy retained marginals.
The original Theorem 2 covariance state-limit estimate is retained verbatim in
the resulting proposition. Trace-norm convergence is a separate obligation.

## P1. The original one-mode reference marginal

`actual_one_mode_gaussian_purity` constructs the symplectic normalizer from the
original positive 2 by 2 covariance and proves the bounded Weyl law of its actual
Fock unitary. Its conjugation of the original density is identified with the
signed Gaussian operator. The square is trace class and its actual trace equals
`1 / (2 * sqrt (det V))`. Off-diagonal covariances and the vacuum boundary are included.

`actual_reference_curvature_purity` and `actual_reference_entropy_purity` apply
this result to the actual partial-trace densities of the same joint reference.
`ms_original_reference_curvature_purity`, `ms_original_reference_entropy_purity`
and `ms_finite_surface_reference_curvature_purity` retain the original MS density
preparation and connect Eq. curvature_purity to the actual operator-square trace.
The plotted numerical values and interval monotonicity certificates remain separate.
Six additional independently stated propositions protect this original scope.

## Validation and preservation

`ReviewV43Spec.lean` and `ReviewV43DynamicsSpec.lean` spell out 46 independent
quantified propositions before their checked theorems. Exact statement guards
reject premise strengthening, surrogate outputs, altered original matrices,
dropped positive-half-line scope and removal of coincident-root cases.
The fifteenth fixed audit block is mandatory in local and hosted release checks.
All historical validators, source contracts, guard calls and audit sets remain.
The v43 parent inventory protects 3666 prior tracked files byte for byte.
The only changed old files are the root imports, README, status and the two
additive audit integration scripts. Lean, mathlib and workflow files are fixed.

`verification/review-v43-final-local-r1/RESULT.json` records the completed fresh
compilation of the first 26 modules, whole project build, 50 guard suites and all
4222 prior candidate targets. Its exact source snapshot and receipt fingerprint
are preserved. Every previously checked Lean proof source is byte-identical in
the final candidate. Aggregate imports and the additive print-audit include the additions.

`verification/review-v43-final-local-r2/RESULT.json` records fresh pinned-Lake
compilation of the three marginal-purity modules from absent artifacts, a full
current-source build, all 50 guard suites and all 4247 named dependency checks.
It verifies all 26 prior checked compiler receipts and their unchanged transitive
Lean sources, source/log fingerprints and clean pinned dependencies. The complete
fresh-replay script `verify_v43_local.py` also supports all 29 modules on a fresh
checkout. Axiom dependency inspection is distinguished from alternative-kernel replay.

Publication is restricted to one non-force push on the existing PR branch and
one exact-head hosted verification. Main and repository visibility are preserved.
Hosted completion is recorded in the PR only after checking the matching-head
run and downloaded audit artifact.

## Remaining original paper obligations

Full paper completion remains false. Remaining work includes global strongly
continuous metaplectic lifting and the actual Schrödinger-generator domain,
maximal quadrature-domain equivalences, integer Hankel-order continuation,
full finite-turn action and geometry with jets, the finite-turn-specific global
reference instantiation, and certified original ODE root intervals, numerical
purity values and figures. The general operator purity formula is completed
separately from those numerical certificates.

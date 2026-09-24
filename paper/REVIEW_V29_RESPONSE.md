# Response to external review v19 — implementation review v29

Baseline: e11ff33229905279b5d70da136283d96f3c84361 (published v28).
The exact latest feedback and manuscript fingerprints are in REVIEW_V29_INPUTS.json.
The original manuscript, numerical parameters and retained environment are preserved.
Full-paper formalization is NOT complete.

## Implemented review bridges

The review's proposed Hilbert–Schmidt PT is now an actual bounded Fock operator,
constructed from square-summable conjugate rows. Its literal matrix coefficients,
HS isometry, involution and adjoint compatibility are proved. The original
trace-class norm controls the operator norm through the HS norm. The canonical
continuous linear map ends in bounded operators, not S1; no global S1-to-S1
continuity or finite-energy-to-trace-class-PT claim has been introduced.

Trace-norm-closed separability implies positivity of this constructed PT. The
actual uncertainty and root-free Gaussian witnesses now conclude nonseparability
without receiving an externally supplied PT. For a general X,Y, the SAME actual
density's covariance identification is still explicit, not smuggled into a map
constructor or replaced with an assigned matrix.

The general local-channel transport uses an alternative to the suggested two
rectangular-cutoff limits: first prove equality of continuous trace-class maps
from finite matrix units, extend reference product action by complex polarization,
and then prove reference-block naturality. The resulting PT equation holds on
the actual trace-class graph for every local channel and reference type. It also
identifies the transported operator with the canonical bounded output PT.

CFC Jordan decomposition now supplies self-adjoint trace-norm contraction of
any actual positive trace-preserving local map. Applied to the original source
TMSV and its original trace-class PT, this constructs the SAME channel output
PT, proves trace one and self-adjointness, gives the bounds 1 <= ||T_out||1 <=
(1+lambda)/(1-lambda), and proves log ||T_out||1 = 0 iff that PT is positive.
Actual all-reference EB implies the zero test. No Gaussian converse or full
Williamson/spectral negativity formula is claimed.

## Independent contracts and verification

Ten source-facing contracts are in Mukanov/Paper/ReviewV29Spec.lean. Eleven new
modules contain 100 named declarations. All 1871 old targets are retained in
the 1971-target audit. The fixed old audit, provenance and scope validators remain unchanged.
The claim dispatchers also execute 49 new scope-mutation guards that freeze all
ten independent propositions; source registration is not a substitute for Lean. Failed local
development attempts and the warm LSP check are retained separately. Only the
fresh all-stage release RESULT.json, its raw logs, and the exact committed-byte
comparison count as publication verification. Existing pinned caches are reused;
this is not a cold rebuild. Hosted success is asserted only for the new exact
HEAD when its actual run completes, never by reusing v28 Actions #38.

## Remaining main obligations

The review's central general Gaussian construction and EB sufficient direction
remain open: actual Weyl operators and uniqueness, general MS/QSI maps, actual
Gaussian prepared states/observables, normalized trace-class measure-and-prepare
including nonzero rank-one X, and identity with the original channel. The general
clock equality, quantitative negativity, general h_S, integer Hankel continuation,
finite-turn geometry/jets and the original numerical/figure certificates remain
separate obligations. The optional cutoff-tail bound is not a renewed prerequisite.

## Additional finalization proofs

The recovered unpublished candidate contained ten modules and 88 targets. Its
source snapshot was saved before edits. LocalNegativity.lean adds eight actual
mathematical theorems: local logarithmic trace-norm contraction, PT graph
transport with monotonicity, same-source composition, post-processing monotonicity,
zero persistence, CP-divisible antitonicity, a strict-revival obstruction and
the source-squeezing logarithmic upper bound. Two new independent contracts
cover general local PT/log monotonicity and the same-TMSV CP-divisibility test.
One initial proof-expression failure was fixed by explicitly reducing the
antitone goal; no theorem hypotheses changed. Its failed log is retained.
The latest attached review has identical bytes to the preceding attachment;
its new filename and exact SHA256 are recorded. Raw Drive metadata was rechecked
during finalization, without claiming a fresh manuscript download.

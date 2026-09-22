# Inflation — Lean 4 formalization

**Review v22. Full-paper formalization remains in progress.**
Current scope: `FORMALIZATION_STATUS.md`.
Acceptance matrix: `paper/REVIEW_V22_ACCEPTANCE.json`.
Proof design and response: `paper/REVIEW_V22_RESPONSE.md`.

## New in this revision

The literal complex oscillatory integral now has the correct negative boundary
term and an explicit uniform inverse-square remainder for both signs of the
frequency. For |omega|=2, |beta|<=B and X>0, the remainder is bounded by
(B+1)(B+4)/(8 X^2). The original complex-power integrand is connected to the
actual conditional improper integral, not used as an assumed closed formula.

The original local-L1/locally-AC theory now has a common-envelope uniform
state/channel theorem on positive compact final-time intervals. One cutoff is
chosen for all parameters. Finite-time propagator bounds are derived from
common raw-coefficient L1 bounds, not assumed. The independent source contract
constructs one global W and gives both state and channel bounds and uniform
limits using that same W and a common preparation cutoff.

There are **36 new named theorems/lemmas**, two production modules and an
independent specification. The fixed axiom manifest retains all **1054**
previous targets and now contains **1090**; all **176** project modules remain
in the root import closure. **51** integrity/negative tests are wired into the
existing local and hosted gates. Counts are not completion percentages.

## Preserved verified baseline

The baseline is v21 `875aaa1f3f9fe060c9d65dc1bd6d56a7de330c40`, with successful
exact-head hosted run #32. It already includes actual Hankel normalization,
benchmark enclosures and physical open region; the original three-protocol
cross-noise resolvent; singular-PSD Bures and finite-observation laws; global
local-L1 dynamics; and the actual preparation-varying retained BD environment.
These are preserved, not redone from the older attached external calculations.

## Remaining scope

Actual bosonic states/POVMs/normal channels, all-reference EB and TMSV operator
semantics; concrete compact-family instantiation of the common analytic
inputs and uniform retained-environment extension; global integer-order
Hankel continuation; finite-turn action/geometry/jets; and validated physical
ODE/numerical/figure claims remain distinct. The Gaussian matrix threshold
T_G is not relabeled operator N_EB.

## Verification and bounded CI cost

Run `python3 scripts/verify_release.py --output verification/review-v22-release`.
The generated RESULT.json records exact source fingerprints, all guard results,
the whole-library build and the complete **1090-target** kernel axiom audit.
Only propext, Classical.choice and Quot.sound are permitted. Original manuscript,
Drive snapshot, bibliography and Lean/mathlib pins are unchanged.

The workflow is unchanged: no ordinary-push trigger, one bounded Ubuntu job,
project-only cache, exact-head checkout and all audits. Changes are batched
for one push after local verification and at most one new hosted run. Hosted
success is reported only for the exact pushed revision, separately on PR #3;
billing records have not been accessed. Full mathematical scope and limitations
are in the status file, not inferred from a green build.

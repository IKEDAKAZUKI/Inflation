# Verified review-v5 integration

This release was checked with **Lean leanprover/lean4:v4.33.1** and mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`. The local check is an incremental build using the existing
cache, not a clean rebuild.

## Exact inputs

- Manuscript SHA-256: `1b9fa81649b3823ca70ec3594360074f25dc40699ba4369c2700b69f47fd7521`.
- Manuscript: 115,278 bytes, 179 equation labels, three theorem labels.
- Source-input manifest digest: `f67adf49c7b51c462bc90e5114067ca7bbf3b97e5bbb47bc16d4ba599d39fc7e`.
- All `71` fingerprinted proof/configuration/audit inputs were unchanged
  across verification. `RESULT.json` contains the per-file SHA-256 list.
- The `base_commit` in RESULT.json is the pre-integration parent, not a claim that
  the old remote source was tested. The release commit contains the exact tested
  input files; commit-blob equality is checked before the non-force push. The PR
  and exact-head CI record the resulting release commit SHA.

## Results

- Full `lake build`: exit 0.
- Project import closure: **48 / 48** modules, including PolynomialWitness,
  TMSVOutput, the new half-line integral layer, and independent PaperSpec proofs.
- Combined Lean name/claim/axiom audit: exit 0.
- Strict axiom audit: **72 / 72** declarations, each exactly once.
- Allowed dependencies only: `propext`, `Classical.choice`, `Quot.sound`.
- Executable proof-escape scan: passed for every project Lean source.
- Axiom-checker guard tests: **10 passed**; claim-checker guard tests: **8 passed**.
- Manuscript and bibliography byte hashes: passed.
- Equation registry: **179 / 179 labels registered**, not 179 proved equations.
- Claim registry: **58 claims**, including all 3 theorem, 13 proposition,
  5 corollary, 3 lemma and 4 figure labels; unsupported statuses are rejected.
- Every command, exit code and elapsed time is recorded in `RESULT.json`.

## Mathematics in this release

The actual complex CP condition is reduced to noise PSD and its scalar/polynomial
criterion. Full output TMSV matrices, the positive reference block, its inverse,
Schur reduction, the determinant identity `det H_PT = -n(n+1) W/4` for `n>0`,
and the full PPT/threshold equivalence are included. Mixed-environment polynomial
certificates retain the environment determinant rather than assuming purity.

The UV layer now has finite-interval integrability on the physical half-line,
`xStar >= xMin > 0`, domain-restricted antitone error bounds, a safe conditional
tail contract, the tail difference identity and the local derivative `P'=-K`.
The actual dressing phase derivative is proved on the same domain. No global
regularity below xMin or absolute integrability of the infinite oscillatory tail
is asserted. Full-output/PPT/certificate and domain derivatives have independent
PaperSpec checks.

## Scope and remaining obligations

This is not a complete formalization of the paper. Arbitrary-reference bosonic
EB/separability and state logarithmic-negativity semantics, Volterra-at-infinity
existence/uniqueness/inverse/tail estimates, actual MS flow and Theorem 2/BD/Theorem 3,
full QSI CP/Hankel/Wasserstein results, finite-turn geometry, and actual ODE/figure
interval certificates remain open implementation obligations. In particular,
polynomial enclosure lemmas do not certify that an ODE satisfies those enclosures.

## CI cost control

One expensive job per explicit ready-for-review transition or manual request;
no ordinary push/synchronize trigger. The job checks out the exact PR head, reuses
caches, has a 20-minute timeout, propagates pipeline failures, and combines the
post-build Lean audits in one load. This directory records local checks; the PR
and Actions run record the remote checks separately.

# Inflation — Lean 4 formalization

Formalization of the Mukhanov–Sasaki / Gaussian-channel manuscript.
**Full-paper formalization is still in progress.** The current completion
boundary is recorded once, in `FORMALIZATION_STATUS.md`; the 16 current review
conditions are in `paper/REVIEW_V19_ACCEPTANCE.json`.

## Review v19

This update preserves the v18 slow-protocol probability bridge and adds:

- Exact genuine Wasserstein formulas for scalar Gaussians and for the source
  bivariate Gaussians with any PSD covariance, including zero and rank one.
- In arbitrary nonempty finite dimension, replacement of any coupling by an
  actual Gaussian coupling with identical full covariance and quadratic cost.
  Gaussian optimality is not assumed; the all-coupling infimum is unchanged.
- The attained source 2x2 Bures trace optimization, using a PSD sandwich and
  a finite Gram/polar proof without marginal invertibility assumptions.
- General diagonal transport scaling and the original QSI D2(u,u)=D1(u) identity.
- A constraint-preserving two-parameter shell chart and a rigorous finite
  rational/Taylor certificate for the four inequalities and coefficient
  monotonicity throughout a specified normalized (s,q) box.
- All finite-J shared Gaussian laws for leading, matched and slow protocols,
  causal-cutoff integrability, the literal operator-norm energy and transport
  bounds, separate Frobenius relaxation, selection consistency, original
  two-time compatibility, and the source sqrt(J V_infinity) window bound.

There are 18 new QSI modules plus independent source-facing specifications,
with 153 theorems/lemmas and 2 named Gaussian-instance proofs added to the fixed
axiom audit (686 -> 841 targets). Counts are not completion percentages.

## What the box certificate does not prove

The chart certificate constructs `QSIReviewFixedTimeBounds` and feeds the
previously proved ordering theorem, but the actual manuscript Hankel amplitudes
have **not** yet been proved to satisfy the signed Wronskian and lie in that box.
The auxiliary rational chart instance is explicitly not the original Hankel point.
Thus the original physical benchmark and its open physical parameter regions
remain uncertified. General-dimension Bures trace optimization is not claimed;
the source bivariate formula is proved and the replacement/reduction is general.

Actual bosonic channels/POVMs, all-reference EB and TMSV operator semantics,
original L1/AC UV generality and sharper/uniform tails, finite-turn geometry and
validated source numerical/figure results remain separate obligations.
No path-space convergence requirement is added to the paper's finite-J results.

## Verification

Lean: `leanprover/lean4:v4.33.1`.
Mathlib: pinned by `lake-manifest.json` at
`0df444a360eaa60ab8c11dca51a86af692955474`.

```sh
lake exe cache get
python3 scripts/check_imports.py
python3 scripts/check_proof_escapes.py
python3 scripts/test_audit_guards.py
python3 scripts/test_claim_guards.py
python3 scripts/test_source_version_guards.py
python3 scripts/check_coverage.py
python3 scripts/check_claims.py
lake build
python3 scripts/prepare_release_audit.py
lake env lean GeneratedReleaseAudit.lean > axiom-audit.log 2>&1
python3 scripts/check_axioms.py axiom-audit.log
```

`check_claims.py` also verifies deterministic regeneration of the boundary
certificate source. `test_claim_guards.py` includes its five negative guards.
The generation script uses exact rational arithmetic; Lean checks the analytic
remainder and arithmetic proof terms. Source reproduction is an integrity gate,
not a substitute for the mathematical proof.

The local new-target kernel check and immutable preflight records are under
`verification/review-v19-release/`. The exact-head CI result on PR #3 is the
independent full-library and full-manifest check; older successful runs do not
verify a new commit. Only `propext`, `Classical.choice`, and `Quot.sound` are allowed.

## Source preservation and cost controls

Both registered manuscript snapshots and the bibliography remain unchanged.
The canonical registry still contains 179 equation labels; source-version
correspondence does not assert a theorem of mathematical equivalence.

Ordinary pushes do not run Actions. The hosted workflow is unchanged: a single
Ubuntu job, exact-head checkout, mathlib distribution cache, cancellation of
superseded runs and a 20-minute cap. Proof debugging is performed locally before
a batched push and one integration run. No account billing records are accessed.

Current scopes: `FORMALIZATION_STATUS.md`.
Detailed response: `paper/REVIEW_V19_RESPONSE.md`.
Acceptance matrix: `paper/REVIEW_V19_ACCEPTANCE.json`.
Historical status: `paper/history/FORMALIZATION_STATUS_through_v18.md`.

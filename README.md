# Inflation — Lean 4 formalization

**Review v21. Full-paper formalization is still in progress.**
Current mathematical scope: `FORMALIZATION_STATUS.md`.
Source-oriented acceptance matrix: `paper/REVIEW_V21_ACCEPTANCE.json`.
Detailed response: `paper/REVIEW_V21_RESPONSE.md`.

## New in this revision

The original local-L1/locally-absolutely-continuous ultraviolet theorem is now
proved without replacing it by the continuous-coefficient special case. The
canonical conditional primitive, existing Volterra series, a.e. Hamiltonian ODE,
pointwise symplecticity, countable global extension, original raw frame,
quantitative state/channel conclusions and normalized uniqueness are connected.
Auxiliary measurability, tail smallness and the dressed Hamiltonian condition
are derived from the source data.

The retained environment is now the actual preparation-dependent entropy
marginal of the independently specified global BD mode family. With the SAME
propagator W, the proof includes its O(1/x0) scalar variation and the source
response/noise periodicity estimate. It does not replace the entropy marginal
by a constant covariance or a pure environment. The physical coefficient stays
massRatio^2+r^2.

The additions contain **75 named theorems/lemmas** in three production modules
plus one independent source specification. All **979** previously verified
audit targets are retained; the fixed manifest now has **1054** targets and
**173** reachable project modules. These counts are not completion percentages.

## Preserved verified baseline

The actual starting commit is `da754d78bcb213ac87c48fd1f8073112fbd4d0d3` (v20),
not the older v19 commit discussed by the attached review. Its local full build
and 979-target audit were independently rerun before this update. The old hosted
run #31 was cancelled; its stale PR description is not a successful CI result.

Preserved v20 results include the actual canonical noninteger Hankel signed
normalization, exact source benchmark enclosures, same-diffusion clock orderings,
nonempty open neighborhood in the original physical parameter plane, and the
three-protocol cross-noise resolvent. Previous singular-PSD Bures, finite-J
protocol laws, actual slow clock, global MS/BD and all earlier results remain.
The original ENNReal clock and all-coupling Wasserstein definitions are unchanged.

## What remains

Actual bosonic states/POVMs/normal CPTP channels, all-reference EB and TMSV
operator semantics; common compact-family uniform and independent sharp
oscillatory estimates; integer-order Hankel continuation over the whole mass
range; finite-turn action/geometry/jets; and validated actual ODE/numerical/figure
claims remain distinct obligations. T_G is still a Gaussian matrix zero, not an
operator-level N_EB until that semantic bridge is proved.

## Verification

Lean is pinned to `leanprover/lean4:v4.33.1`. Mathlib remains at
`0df444a360eaa60ab8c11dca51a86af692955474` in `lake-manifest.json`.
Both registered manuscript snapshots, the bibliography and the Lean/mathlib
pins are unchanged. The CI scheduling and audit gates are preserved; project-only
caching and a bounded 30-minute cold-build ceiling are added below.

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

`check_claims.py` also checks deterministic certificate reproduction and the
new source-scope integrity gates. Seven new tests reject baseline deletion,
changed baseline bytes, duplicate targets, continuous-coefficient substitution,
removed environmental variation and an incorrect mass convention. These textual
integrity tests do not substitute for the independent Lean contracts.

Run the immutable full local verifier with:

```sh
python3 scripts/verify_release.py --output verification/review-v21-release
```

Only `propext`, `Classical.choice`, and `Quot.sound` are allowed by the fixed
axiom audit. Full local results and exact-head hosted CI results are recorded
separately; an earlier green run never certifies a later commit.

## Cost controls

Ordinary pushes do not start Actions. Verification still uses one Ubuntu job,
exact-head checkout, the pinned mathlib distribution cache and cancellation of
superseded runs. The previous cold run was cancelled at the 20-minute ceiling;
this revision permits one complete cold verification with a **30-minute cap**.
Only `.lake/build` is cached separately. Dependency packages and the entire
`.lake` directory are never included in that project cache. All theorem targets,
source hashes and proof gates remain mandatory, and the three source-version
guards now also run on GitHub. The local and hosted guard totals are both 42.

The workflow-only change was committed through the authorized GitHub connector;
the proof and report changes are batched into one subsequent push. Neither action
starts CI until the PR is marked ready. Only one new exact-head integration run
is requested after local checks. Runtime and cache reuse are reported from the
actual run, not inferred from this change. No billing records are accessed.

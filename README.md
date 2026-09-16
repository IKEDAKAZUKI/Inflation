# Inflation — Lean 4 formalization

Lean 4 formalization of the Mukhanov–Sasaki / Gaussian-channel manuscript.
This repository is still an in-progress formalization of the full paper.

## Review v14: concrete MS at every positive scale and raw BD boundary uniqueness

The concrete constant-turn MS coefficients now construct all UV hypotheses,
the canonical real fundamental matrix and its raw MS evolution. Positive-frequency
modes are independently specified and identified by realification and uniqueness.
The same construction gives exact covariance transport and a fixed-parameter
inverse-scale BD covariance tail. Two explicit preparation subsequences have
different response determinants while their covariance limits agree with the
independently characterized boundary solution.

The new `Paper/ConcreteCompletion` module extends the same physical state/channel
construction to every positive final scale, proves raw positive-frequency
existence and uniqueness, and connects the actual QSI dynamics to finite
Gaussian-threshold crossing and eventual matrix EB.

QSI results connect the actual noise integral to the Lyapunov covariance,
prove response decay and noise convergence in the light-mass regime, and derive
stationary uncertainty from finite-time CP. Microscopic Hankel diffusion,
operator-level bosonic semantics and EB-time uniqueness are not inferred.

Read `FORMALIZATION_STATUS.md`, `COVERAGE.md`, and `paper/CLAIMS.yaml` for the
exact proof scopes and remaining obligations. Theorem 3's concrete covariance
formulation is distinguished from the still-partial full Theorem 2 and BD proposition.
The eight files in `research/review-v10-drafts/` remain historical drafts; their
presence is not counted as a proof. Their repaired descendants are under `Mukanov/`.

## Source identity

`paper/manuscript/main.tex` is the unchanged formalization-aligned source with
179 equation labels. The exact Drive source requested on September 15 is also
preserved at `paper/versions/drive-20260910-manuscript.tex`.
`paper/SOURCE_VERSIONS.json` hashes both versions and records six renamed or
reorganized labels. Label correspondence is not a mathematical-equivalence claim.

## Verification

```sh
lake build
python3 scripts/check_source_versions.py
python3 scripts/check_claims.py
python3 scripts/prepare_release_audit.py
lake env lean GeneratedReleaseAudit.lean > axiom-audit.log
python3 scripts/check_axioms.py axiom-audit.log
```

`python3 scripts/verify_release.py --output verification/local-release` runs the
full release gate with immutable input hashes. All project modules must be
reachable from the root. Independent specifications and a fixed axiom manifest
are checked in addition to proof-escape and negative guard tests.

## CI cost policy

Ordinary pushes do not trigger the expensive workflow. It runs only on an explicit
ready-for-review transition or manual dispatch. The workflow uses the exact head,
cancels superseded runs, keeps mathlib's precompiled cache, disables whole-.lake
GitHub cache archives, and retains the 20-minute job limit and all verification gates.

# Verification

The package pins Lean and Mathlib through `lean-toolchain` and `lake-manifest.json`.
The current source is the 26-page collaborator manuscript dated October 10, 2026,
registered in `paper/source.json`.

```sh
lake exe cache get
lake build
python3 scripts/verify.py
```

The library contains 339 Lean modules, including the `Inflation` entry. Four test
modules check the original complete theorem statements, boundary regressions,
the new feature-response specifications, and transitive axiom dependencies.

The verification script checks 56 mathematical source interfaces, runs 20
Python regression checks, and audits 148 declarations against the dependency
set `Classical.choice`, `Quot.sound`, and `propext`. It records command exit codes,
log hashes, and the source inventory before and after verification.

`Tests/FeatureResponse.lean` states the kick covariance, all-strength variance,
harmonic envelope, exact amplitude, period mean, logarithmic period, and same-BD
transport propositions independently. Its boundary tests cover zero kick,
zero and maximal amplitudes, and an explicit cross-covariance contribution.
The current Proposition 1 and Theorem 1 are checked against the preserved
complete specifications of the original public theorems.

The accompanying PDF is preserved byte for byte. Equation (69)'s fitted 0.043
and equation (71)'s empirical relation are registered separately from the exact
feature identities and exact harmonic statistics. See [Feature response](FeatureResponse.md).

The commands support a fresh checkout using the pinned external dependency cache.
Generated artifacts are kept in `.lake/`, and local verification reports are kept
in `.verification/`. The source distribution contains the mathematical source,
tests, manuscript, documentation and reproducibility scripts.

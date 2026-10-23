# Verification

The package pins Lean and Mathlib through `lean-toolchain` and `lake-manifest.json`.
The current source is the 28-page supplied manuscript dated October 10, 2026,
registered in `paper/source.json`.

```sh
lake exe cache get
lake build
python3 scripts/verify.py
```

The library contains 354 Lean modules, including the `Inflation` entry. Five test
modules check the original complete theorem statements, boundary regressions,
the new feature-response specifications, and transitive axiom dependencies.

The verification script checks 56 mathematical source interfaces, runs 20
Python regression checks, and audits 367 declarations against the dependency
set `Classical.choice`, `Quot.sound`, and `propext`. It records command exit codes,
log hashes, and the source inventory before and after verification.

`Tests/FeatureResponse.lean` states the kick covariance, all-strength variance,
harmonic envelope, exact amplitude, period mean, logarithmic period, and same-BD
transport propositions independently. Its boundary tests cover zero kick,
zero and maximal amplitudes, and an explicit cross-covariance contribution.
The current Proposition 1 and Theorem 1 are checked against the preserved
complete specifications of the original public theorems.

The accompanying PDF is preserved byte for byte. Equation (69)'s fitted 0.043
remains a numerical calibration. Equation (71) is the current analytic Theorem 2.
Its completed preparation-limit clause and the remaining full-theorem proof
obligations are tracked in [Modulation status](ModulationStatus.json).

The commands support a fresh checkout using the pinned external dependency cache.
Generated artifacts are kept in `.lake/`, and local verification reports are kept
in `.verification/`. The source distribution contains the mathematical source,
tests, manuscript, documentation and reproducibility scripts.


## Appendix E verification boundary

`Tests/Modulation.lean` gives 32 independent full-type specifications and
boundary regressions. These include negative coupling, zero bare mass, the
repeated stable root, zero-amplitude rows, the actual physical generator and
the order of limits. The unconditional source target is checked as a proposition
with its complete quantifiers. Its type equality is distinct from a proof of
that proposition. The conditional closure has `AnalyticConnectionEvidence`
explicitly in its type.

All 14 new proof modules and their aggregation module are included in the single
library entry. The axiom audit includes every new declared proof and definition,
the independent specifications, and all previously selected audit targets.
`ModulationStatus.json` keeps the full-source completion flags separate from the
completed model preparation limit and Gamma-factor identities.

The manuscript bundle is checked against its uploaded hashes, including the
PDF, matching TeX, bibliography, and figures. Source guards also verify that
the supplied manuscript Theorem 2, equation (71), and Appendix E labels exist.

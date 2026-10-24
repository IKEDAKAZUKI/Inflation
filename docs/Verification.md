# Verification

Lean and Mathlib are pinned to 4.33.1. `lake-manifest.json` fixes all transitive
dependencies. The unchanged 28-page manuscript and its nine accompanying files
are checked against their supplied hashes.

```sh
lake exe cache get
python3 scripts/verify.py
```

The accepted package contains 414 library modules and seven test modules.
The checker requires all library modules to be reachable from `import Inflation`
in an acyclic graph. It checks 135 mathematical interfaces, preserving the
previous 94 fingerprints, and exercises 50 mutation and audit regressions.

The transitive axiom audit covers 891 declarations. The accepted set is
`Classical.choice`, `Quot.sound` and `propext`. Every new declared proof and
definition is registered together with all earlier audit targets. Public source
and tests are checked for proof escapes, custom axioms and unsafe evaluation.

## Complete independent specifications

`Tests/Theorem2Completion.lean` applies `Inflation.Cosmology.theorem2` directly
to an independent complete source type. It separately checks construction of the
connection evidence, the nonzero normalization, the physical ultraviolet Gram
limits and E29 with all strict subgap exponents and common scale thresholds.

`Tests/FeatureRemainders.lean` directly checks the physical equation (66), its
all-strength polynomial error, the harmonic envelope error and the stronger
uniform fraction estimate. The source signal contains the same correlated BD
covariance and its positive variance denominator.

Boundary tests retain negative coupling, zero bare mass, the repeated entropy
root, zero-amplitude Lipschitz regularity, rank-changing channels and zero kick.
The prior Proposition 1 and Theorem 1 statements remain unchanged.

The completion guard requires the exact public proof of `theorem2Statement`,
registered full-type fingerprints, direct specification applications and audit
targets. Completion flags alone cannot satisfy the guard. Regressions reject
restricted signs, omitted zero mass, altered limit order, assumed connection
data, restricted decay exponents, dependent cutoffs, changed covariance inputs,
removed quadratic kick terms and weakened normalization conditions.

## Reproducibility records

The verifier builds the public library and all specification modules, then runs
the transitive axiom inspection. It records exit codes, elapsed times, log
hashes and the full package inventory before and after verification. A run
succeeds only when the source inventory is unchanged and every project module
has a built artifact. Logs and receipts are stored in `.verification/` and are
excluded from the source distribution.

External dependency caches and unchanged project artifacts may be reused.
The final acceptance run uses a separate publication tree containing only the
selected package files. The source archive and toolchain pins are preserved.
Local compilation, axiom inspection and hosted CI are recorded separately.
No automatic GitHub Actions workflow is included.

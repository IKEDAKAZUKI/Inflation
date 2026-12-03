# Verification and reproducibility

The package pins Lean 4.33.1 and the complete external dependency graph in
`lean-toolchain` and `lake-manifest.json`. The mathematical entry point is
`import Inflation`. The [theorem guide](Theorems.md) identifies declarations by topic.

## Fresh project build

Use a fresh clone, then run

```sh
lake exe cache get
lake build
python3 scripts/verify.py
```

The cache command obtains artifacts for the pinned external dependencies. The
project's Lean modules are compiled from their source files in the fresh tree.
The verification command also builds the independent specifications and inspects
transitive axiom dependencies. The accepted foundational dependencies are
`Classical.choice`, `Quot.sound`, and `propext`.

## Mathematical checks

`Tests/TheoremStatements.lean` independently states the complete entanglement-
breaking and ultraviolet results, together with the operator-level supporting
claims. `Tests/ModulationTheorem.lean` states the complete ordered physical limit,
the construction of connection data, and the full finite-scale estimate.
`Tests/FeatureRemainders.lean` states the correlated-BD feature and envelope
bounds. Each specification is proved by applying the corresponding public
result directly.

The regression modules retain nonpositive determinant boundaries, rank-one
responses, finite positive input energy, general ultraviolet tails, negative
coupling, zero mass, repeated stable roots, and zero kick. They preserve the
order of limits and the independence of preparation covariance and environment.

`scripts/verify.py` checks Lean source structure, complete-interface fingerprints,
independent specifications, pinned dependencies, the import graph, and package
contents. It also checks the distributed PDF and image files. Mutation tests
exercise the mathematical interfaces, audit parser, and basic PDF checks.
`Tests/Axioms.lean` inspects the actual proofs and their imported dependencies.

## Reports

Each verification creates a local `.verification/` directory containing command
logs, exit codes, the source inventory digest, and its acceptance result. The
source is fingerprinted before and after execution. The report states whether
the complete library, specification build, and axiom inspection succeeded.
Generated objects and local reports remain separate from the source package.

The verification also inspects project diagnostics. Complete theorem types and
important definitions are checked against their registered fingerprints and
independent specifications.

## Manuscript and figures

The repository publishes the [manuscript](../paper/manuscript.pdf) and its
vector figure PDFs. The manuscript source and bibliography are not included.
The [theorem guide](Theorems.md) relates the paper to Lean declarations by topic.

Verification checks that the manuscript and five figure PDFs have PDF headers,
final cross-reference offsets, and end markers. It also checks the README PNG
header and end marker. The report records the SHA-256 fingerprints of the actual
manuscript PDF and README image. These are file-structure checks and do not
check typesetting or infer mathematical correspondence from the PDF.

The README image is rendered from `paper/figures/feature_response.pdf` by
`scripts/export_figure.py`, which requires Python 3 with PyMuPDF. The displayed
numerical benchmark illustrates the analytic statements described in the
theorem and feature-response guides.

## Retained-environment specifications

`Tests/RetainedEnvironment.lean` independently states the varying-environment
period estimate, the inverse-square marginal rate, the physical inverse-linear
rate, and the common-control family theorem. Its boundary tests preserve the
actual preparation-time covariance, zero noise at unit response, and negative
coupling with zero bare mass. The public declarations and supporting
lemmas are included in the registered transitive axiom inspection.

## Numerical reproduction

The [numerical guide](Numerics.md) gives commands for the ultraviolet-memory,
modulation, entanglement, and stochastic calculations. Saved arrays, tabulated
results, and parameter settings accompany the scripts. Numerical validation
checks the specified computations and their agreement with the manuscript.
The Lean checks establish the analytic statements under their explicit hypotheses.

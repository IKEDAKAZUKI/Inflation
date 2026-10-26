# Verification and reproducibility

The package pins Lean 4.33.1 and the complete external dependency graph in
`lean-toolchain` and `lake-manifest.json`. The primary mathematical entry is
`import Inflation`. Paper-numbered declarations belong to `Inflation.Cosmology`.

## Fresh project build

Use a fresh clone or extract the source ZIP into a new directory, then run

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

`scripts/verify.py` checks source structure, complete-interface fingerprints,
source metadata, registered manuscript labels, the import graph, and package
contents. Mutation tests exercise the mathematical interfaces and audit parser.
`Tests/Axioms.lean` inspects the actual proofs and their imported dependencies.

## Reports

Each verification creates a local `.verification/` directory containing command
logs, exit codes, the source inventory digest, and its acceptance result. The
source is fingerprinted before and after execution. The report states whether
the complete library, specification build, and axiom inspection succeeded.
Generated objects and local reports remain separate from the source package.

The compiler can emit style diagnostics independently of proof acceptance.
Publication verification inspects project diagnostics in addition to successful
command exits. Changes to declaration fingerprints are accepted after comparison
of complete types and important definitions, followed by the independent tests.

## Manuscript and figure

`paper/source.json` identifies the paper, its source files, and the current
paper-to-declaration map. `paper/build.py` compiles the manuscript with resolved
cross-references and scholarly PDF metadata. It requires TeX Live and PyMuPDF
1.26.7.

The README image is rendered from `paper/figures/fig5_response.pdf` by
`scripts/export_figure.py`. Its source and image checksums are recorded in
`docs/figures/source.json`. The displayed numerical benchmark illustrates the
analytic statements described in the theorem and feature-response guides.

## Retained-environment specifications

`Tests/RetainedEnvironment.lean` independently states the varying-environment
period estimate, the inverse-square marginal rate, the physical inverse-linear
rate, and the common-control family theorem. Its boundary tests preserve the
actual preparation-time covariance, zero noise at unit response, and negative
coupling with zero bare mass. Every new public declaration and supporting
lemma is included in the registered transitive axiom inspection.

The source registration is checked against pinned metadata in the test
requirements. The registration fixes the actual accompanying files, while
manuscript revisions have their own PDF and TeX identities.

## Reference manuscript

The registered reference is the 29-page manuscript accompanying this release.
Its Data availability statement gives the completed Lean 4 formalization and
repository link. The theorem-to-file correspondence is maintained in the
software guides. `paper/source.json` pins the PDF, matching TeX, bibliography,
figures, and the mathematical proof commit. The independent requirements
register the same manuscript identity.

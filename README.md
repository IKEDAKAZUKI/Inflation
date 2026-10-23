# Inflation

A Lean 4 library for the Gaussian-channel description of inflationary
perturbations. The established core contains Proposition 1 and Theorem 1 of
*No Unique Quantum-to-Classical Transition: Inflationary Perturbations as
Quantum Channels*, by Kazuki Ikeda and Yaron Oz.

```lean
import Inflation

#check Inflation.Cosmology.proposition1
#check Inflation.Cosmology.theorem1
#check Inflation.Bosonic.finite_energy_spectral_criterion
#check Inflation.Bosonic.hamiltonian_energy_spectral_criterion
```

## Mathematical scope

Proposition 1 proves that a physical one-mode Gaussian channel with nonpositive
response determinant is entanglement breaking. Its conclusion quantifies over
all density inputs and external reference systems, including zero and nonzero
rank-one responses.

Theorem 1 constructs a normalized fundamental solution for a general
ultraviolet coupling profile with a nonzero limit. The raw Hamiltonian is
locally integrable on the positive half-line. Solutions are locally absolutely
continuous and satisfy the differential equation almost everywhere. The exact
oscillatory, remainder and coupling tails control both covariance convergence
to the uniquely characterized Bunch-Davies covariance and one-period changes
of the channel invariants. The preparation covariance family and the fixed
channel environment are independent arguments. Constants are independent of
the preparation scale for each fixed background and final scale.

The library also includes operational Gaussian-channel criteria, actual
measurement-and-preparation maps, the finite-positive-energy spectral
criterion in equations (35)-(36), preparation by a positive input Hamiltonian,
exact Bunch-Davies transport, and the analytic constant-coupling
Mukhanov-Sasaki state/response separation. Numerical figure reconstruction,
finite-turn parameter certificates, and the stochastic-inflation comparison
are outside this package's scope.

## Reading the library

`Inflation/Cosmology.lean` contains the short application-level entry to
Proposition 1 and the fully quantified statement of Theorem 1. The proof modules
form an acyclic import graph.

| Area | Mathematical role |
| --- | --- |
| `Inflation/Analysis/` | Volterra constructions, conditional integrals and absolute continuity |
| `Inflation/Symplectic/` | Canonical forms, symplectic evolution and finite extension |
| `Inflation/Bosonic/` | Fock operators, trace-class maps, Weyl actions and physical Gaussian outputs |
| `Inflation/Gaussian/` | Covariance criteria, channel invariants and finite-energy statements |
| `Inflation/Ultraviolet/` | Exact tails, normalized solutions, independent BD modes and state/channel estimates |
| `Inflation/MukhanovSasaki/` | Constant-coupling generator and analytic state/response separation |

Start with `Symplectic/Indices.lean`, `Symplectic/Omega.lean`, and
`Gaussian/Channel.lean` for conventions. For Proposition 1, proceed to
`Bosonic/EntanglementBreaking.lean` and `Gaussian/FiniteEnergy.lean`. For
Theorem 1, follow `Ultraviolet/Tails.lean`, `TailBounds.lean`,
`PositiveFrequency.lean`, `Propagator.lean`, `StateChannel.lean`, and
`Corollaries.lean`. The source correspondence is in `docs/Theorems.md`, with the new proof components described in `docs/AppendixE.md`.

## Installation and build

Install the Lean toolchain manager `elan`, then work in this directory.
`lean-toolchain` pins Lean 4.33.1. `lake-manifest.json` fixes Mathlib and every
transitive dependency. Keep these files unchanged when reproducing the build.

```sh
lake exe cache get
lake build
```

The first command obtains the cache for the pinned external dependencies.
A compatible external cache can be reused. The second command compiles the
project from its Lean sources. Project object files and dependency caches
are not included in the source distribution.

## Verification

```sh
python3 scripts/verify.py
```

This command checks the package layout, the exact manuscript identity, the
import graph and proof-escape policy. It builds the library and independent
specifications, checks boundary regressions, and audits the main theorems and
important helper declarations. The accepted dependencies are
`Classical.choice`, `Quot.sound`, and `propext`. Imported proofs are included
in the transitive axiom inspection. Detailed output is written to the ignored
`.verification/` directory and excluded from the source distribution.

`Tests/TheoremStatements.lean` spells out complete mathematical propositions
independently of the public declarations. `Tests/Regression.lean` retains
rank-changing response cases, the exact tail identities and the independent
BD boundary condition. Tests depend on the public library. The public library
does not import tests or verification commands.

No automatic GitHub Actions workflow is included. Verification can be run
locally without creating hosted jobs.

## Manuscript and citation

The unchanged 28-page supplied manuscript dated October 10, 2026 is `paper/manuscript.pdf`. Its title,
authors and SHA-256 are recorded in `paper/source.json`. Cite the manuscript
when using the mathematical results. `CITATION.cff` provides machine-readable
citation metadata.

## Attribution and permissions

The formalization is associated with Kazuki Ikeda's Inflation project. The
mathematical source is the joint manuscript by Kazuki Ikeda and Yaron Oz.
Mathlib, Lean and other external dependencies retain their respective
licenses and copyright notices. They are resolved through the pinned manifest
and are not bundled as project source.

A project-wide distribution license for the formalization and permission for
redistribution of the manuscript must be specified by their rightsholders.
`LICENSE` records the current permission status and grants no new license.

## Localized curvature features

The current 28-page manuscript bundle, dated October 10, 2026, supplies a new Theorem 2 and its Appendix E proof.
Its Proposition 1 and Theorem 1 are exposed through `Inflation.Cosmology`.
The earlier `Inflation.theorem1` and `Inflation.theorem2` names retain their original types.

The [feature-response guide](docs/FeatureResponse.md) connects equations (61)-(63)
to an exact all-strength quadratic kick on the same correlated covariance.
Equations (68) and (70) give a phase-invariant amplitude, an attained range,
and an exact period mean of one half. The general harmonic and logarithmic-period
structure used in (69) is also verified. Its fitted value 0.043 is the manuscript's
numerical calibration. Equation (71) is now stated as Theorem 2. Its analytic proof components and remaining connection steps are recorded in `docs/AppendixE.md`.

```lean
#check Inflation.Features.equation61
#check Inflation.Features.equation62
#check Inflation.Features.equation68
#check Inflation.Features.equation70
#check Inflation.Features.envelope_period_mean
```


## Theorem 2 and Appendix E

The new manuscript promotes the previous numerical sech relation to an analytic
ordered-limit theorem for every real nonzero coupling and finite nonnegative bare
mass. The preparation limit at every fixed positive observation scale is proved
from the original Mukhanov–Sasaki generator.

The extension verifies the row invariant, adjoint reduction, actual residue
spectrum, Fourier differentiation, Gamma-factor cancellation, and the ordered-limit
reduction. The full physical sech conclusion still requires the convergent
Legendre connection and quantitative late-projection constructions. Those
premises are explicit in the conditional theorem and in the independent tests.

```lean
#check Inflation.Cosmology.theorem2_preparation_limit
#check Inflation.Modulation.connection_ratio
#check Inflation.Modulation.normalized_connection_row_invariant
#check Inflation.Cosmology.theorem2_with_connection_data
#check Inflation.Cosmology.theorem2Statement
```

The [Appendix E guide](docs/AppendixE.md) compares the manuscript versions,
describes each proved unit, and identifies the remaining analytic constructions.
[Machine-readable status](docs/ModulationStatus.json) separates the completed
preparation-limit clause from the complete source-theorem target.

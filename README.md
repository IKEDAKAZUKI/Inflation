# Inflation

A Lean 4 formalization of Proposition 1, Theorem 1 and Theorem 2 of
*No Unique Quantum-to-Classical Transition: Inflationary Perturbations as
Quantum Channels*, by Kazuki Ikeda and Yaron Oz.

```lean
import Inflation

#check Inflation.Cosmology.proposition1
#check Inflation.Cosmology.theorem1
#check Inflation.Cosmology.theorem2
#check Inflation.Cosmology.theorem2_finite_scale
#check Inflation.Cosmology.equation66_error
#check Inflation.Cosmology.harmonic_envelope_error
```

## Main results

Proposition 1 establishes entanglement breaking for physical one-mode Gaussian
channels with nonpositive response determinant, for every density input and
external reference. The finite-positive-energy spectral criterion and positive
input-Hamiltonian preparations are included.

Theorem 1 constructs the normalized fundamental solution for the general
ultraviolet coupling profile. The physical oscillatory, remainder and turn tails
control covariance convergence to the uniquely characterized Bunch-Davies state
and one-period changes of the channel invariants. Its raw dynamics are locally
absolutely continuous and satisfy the original equation almost everywhere.

Theorem 2 proves the ordered physical modulation law for every real nonzero
constant coupling and finite nonnegative bare mass. Its endpoint coefficient,
real Fourier adjoint, nonzero normalization and nonzero late functional are
constructed from the same Mukhanov-Sasaki dynamics. The public theorem has type
`Inflation.Cosmology.theorem2Statement` with no additional connection premise.

The completed error estimates include Appendix E29 for every strict subgap
exponent, with common independent preparation and observation thresholds.
Equation (66) retains the full correlated BD covariance, proves a positive
normalization denominator, and bounds both kick orders. The actual response
fraction approaches its logarithmic harmonic with an inverse-preparation error.

The manuscript, dependency pins and earlier theorem interfaces are preserved.
The legacy entries `Inflation.theorem1` and `Inflation.theorem2` retain their
original meanings. Current manuscript numbering is provided by
`Inflation.Cosmology`.

## Mathematical sources

| Directory | Role |
| --- | --- |
| `Inflation/Analysis/` | Volterra constructions, conditional integrals and absolute continuity |
| `Inflation/Symplectic/` | Canonical forms and symplectic evolution |
| `Inflation/Bosonic/` | Concrete Fock channels, density operators and Gaussian outputs |
| `Inflation/Gaussian/` | Channel criteria, invariants and finite-energy statements |
| `Inflation/Ultraviolet/` | Exact tails, normalized solutions and BD identification |
| `Inflation/MukhanovSasaki/` | Physical constant-coupling generator and state/response separation |
| `Inflation/Features/` | Exact correlated kicks and harmonic envelope identities |
| `Inflation/Modulation/` | Constructed Legendre/Fourier connection, physical late projection and sharp errors |

The [theorem map](docs/Theorems.md), [Appendix E proof guide](docs/AppendixE.md)
and [feature-response guide](docs/FeatureResponse.md) describe the source
correspondence. [Machine-readable proof status](docs/ModulationStatus.json)
records the completed analytic coverage. Numerical figure reconstructions,
finite-turn parameter scans and QSI numerical calculations remain outside this
formalization. The fitted coefficient 0.043 retains its numerical meaning.

## Reproduction

Install the Lean toolchain manager `elan` and work in this directory. Lean and
Mathlib are pinned to 4.33.1. The manifest fixes every transitive dependency.

```sh
lake exe cache get
python3 scripts/verify.py
```

The verification command builds the public library and independent full-type
specifications, checks the exact manuscript identity and 135 mathematical
interfaces, runs 50 guard regressions, and audits 891 declarations transitively.
The accepted foundational axioms are `Classical.choice`, `Quot.sound` and
`propext`. The complete theorem and error specifications are applied directly
to their public proofs in `Tests/Theorem2Completion.lean` and
`Tests/FeatureRemainders.lean`.

The public entry reaches all 414 library modules in an acyclic import graph.
Seven test modules preserve the earlier boundary cases and add negative
coupling, zero mass, the repeated root, all strict subgap rates and zero kick.
Verification logs, source inventories and command receipts are written to the
ignored `.verification/` directory. Dependency caches may be reused and are
kept outside the distributed mathematical source.

No automatic GitHub Actions workflow is included. Local verification creates
no hosted Actions jobs.

## Manuscript and citation

The unchanged 28-page manuscript dated October 10, 2026 is
`paper/manuscript.pdf`. Its matching TeX, bibliography and figures are checked
against the supplied hashes in `paper/source.json`. Cite the manuscript when
using the mathematical results. `CITATION.cff` provides citation metadata.

## Attribution and permissions

The formalization is associated with Kazuki Ikeda's Inflation project. The
mathematical source is the joint manuscript by Kazuki Ikeda and Yaron Oz.
Mathlib, Lean and other external dependencies retain their respective
licenses and copyright notices. They are resolved through the pinned manifest
and are not bundled as project source.

A project-wide distribution license for the formalization and permission for
redistribution of the manuscript must be specified by their rightsholders.
`LICENSE` records the current permission status and grants no new license.

# Inflationary perturbations as quantum channels

**Lean 4 proofs of entanglement breaking, Bunch–Davies limits, and the constant-turn modulation law.**

This library formalizes the principal analytic results of *No Unique Quantum-to-Classical Transition: Inflationary Perturbations as Quantum Channels*, by **Kazuki Ikeda and Yaron Oz**. It connects the coupled curvature–entropy Mukhanov–Sasaki dynamics to concrete bosonic quantum channels and derives quantitative bounds for state covariance, entanglement transmission, and feature-response modulation.

[Download source ZIP](https://github.com/IKEDAKAZUKI/Inflation/releases/download/v0.2.1/Inflation.zip) · [Manuscript](paper/manuscript.pdf) · [Lean theorems](Inflation/Cosmology.lean) · [Proof guide](docs/AppendixE.md) · [Verification](docs/Verification.md) · [Mathematical scope](docs/FormalizationScope.md) · [Companion repository](https://github.com/IKEDAKAZUKI/Quantum-to-Classical-Limit-for-Inflationary-Perturbations)

## Get the library

The **[v0.2.1 source release](https://github.com/IKEDAKAZUKI/Inflation/releases/tag/v0.2.1)** contains the complete analytic library, independent theorem tests, verification scripts, the manuscript PDF and TeX, and its figures. Download `Inflation.zip`, extract it, and run the commands in [Build and use](#build-and-use). The release provides SHA-256 checksums for the archive and its source files.

The accompanying manuscript is the 29-page reference edition. Its PDF, matching TeX, bibliography, and vector figures are identified by the checksums in [`paper/source.json`](paper/source.json).

The source tree is organized around [`Inflation/Cosmology.lean`](Inflation/Cosmology.lean), which exposes the manuscript-numbered results. [`docs/Theorems.md`](docs/Theorems.md) maps paper equations to their Lean declarations, and [`docs/AppendixE.md`](docs/AppendixE.md) follows the construction proving Theorem 2.

## The constant-turn modulation law

For a nonzero real turn coupling $r$ and a finite bare mass $m\ge0$, the relative feature-response amplitude satisfies

$$
\lim_{\ell\to0^+}\lim_{t\to\infty}R(r,m,\ell,t)
=\operatorname{sech}\!\left(\frac{\pi|r|}{2}\right).
$$

The proof constructs the real Legendre solution, its Fourier adjoint, the ultraviolet connection coefficients, and the late curvature functional of the same physical flow. The mass-dependent normalization cancels in the amplitude ratio.

<a href="paper/manuscript.pdf"><img src="docs/figures/modulation.png" width="670" alt="The manuscript's localized-feature benchmark, showing the logarithmic envelope, the fast feature response, and the dependence of relative modulation on turn coupling."></a>

*The manuscript's feature-response figure. The curves and sampled points illustrate the analytic modulation law and its finite-scale corrections. The image is rendered directly from the supplied vector figure.*

## Main results

| Manuscript result | Mathematical content | Public declaration |
| :--- | :--- | :--- |
| Proposition 1 | Entanglement breaking at nonpositive response determinant for every input density and external reference | `Inflation.Cosmology.proposition1` |
| Theorem 1 | General ultraviolet covariance convergence, independently characterized BD modes, and preparation-periodic channel invariants | `Inflation.Cosmology.theorem1` |
| Theorem 2 | The physical ordered modulation limit for all $r\ne0$ and $m\ge0$ | `Inflation.Cosmology.theorem2` |
| Appendix E29 | A common two-scale bound for every strict subgap decay exponent | `Inflation.Cosmology.theorem2_finite_scale` |
| Equation (66) | Controlled correlated-BD feature response, including both kick orders and a positive normalization denominator | `Inflation.Cosmology.equation66_error` |
| Harmonic envelope | Inverse-preparation error for the actual finite-scale response fraction | `Inflation.Cosmology.harmonic_envelope_error` |

The finite-positive-energy criterion is available as `Inflation.Bosonic.finite_energy_spectral_criterion`. It identifies the spectral formula and the entanglement-breaking test for the same partially transposed output, including positive input-Hamiltonian preparations.

The ultraviolet theorem keeps the joint preparation covariance and fixed channel environment as independent data. The modulation theorem retains negative coupling, zero mass, and repeated stable eigenvalues. Its finite-scale constants are chosen before the two independent physical scales are quantified.

## The retained BD environment

The entropy marginal changes with the preparation scale. The library derives
its period-difference estimate from the same normalized BD flow and proves
that the environmental symplectic-eigenvalue error has inverse-square decay.
The full replacement-channel invariant difference retains inverse-linear decay.
Common normalized-tail controls also yield shared constants for parameter
and observation families. The [retained-environment guide](docs/RetainedEnvironment.md)
gives the statements and their proof structure.

```lean
#check Inflation.Cosmology.retained_environment_periodicity
#check Inflation.Cosmology.retained_environment_inverse_square
#check Inflation.Cosmology.retained_environment_period_rate
#check Inflation.Cosmology.uniform_environment_periodicity
```

## Build and use

Install the Lean toolchain manager [elan](https://github.com/leanprover/elan), then run

```sh
git clone https://github.com/IKEDAKAZUKI/Inflation.git
cd Inflation
lake exe cache get
lake build
python3 scripts/verify.py
```

The project pins **Lean 4.33.1** and the complete Mathlib dependency set in `lean-toolchain` and `lake-manifest.json`.

```lean
import Inflation

#check Inflation.Cosmology.proposition1
#check Inflation.Cosmology.theorem1
#check Inflation.Cosmology.theorem2
#check Inflation.Cosmology.theorem2_finite_scale
#check Inflation.Cosmology.equation66_error
#check Inflation.Cosmology.harmonic_envelope_error
```

## Mathematical organization

| Directory | Role |
| :--- | :--- |
| [`Analysis`](Inflation/Analysis) | Volterra solutions, conditional integrals, and absolute continuity |
| [`Symplectic`](Inflation/Symplectic) | Canonical forms and symplectic evolution |
| [`Bosonic`](Inflation/Bosonic) | Fock operators, density matrices, channels, and partial transpose |
| [`Gaussian`](Inflation/Gaussian) | Covariance criteria, channel invariants, and finite-energy statements |
| [`Ultraviolet`](Inflation/Ultraviolet) | Exact tails, normalized solutions, BD identification, and state–channel limits |
| [`MukhanovSasaki`](Inflation/MukhanovSasaki) | The constant-turn generator and analytic response separation |
| [`Features`](Inflation/Features) | Correlated quadratic kicks and harmonic identities |
| [`Modulation`](Inflation/Modulation) | Endpoint analysis, physical connection data, late-time stability, and error estimates |

Within `Modulation`, row operations and connection data precede the ordered-limit argument. The endpoint and late-time constructions meet through the conserved pairing. The [proof guide](docs/AppendixE.md) traces these dependencies and the correspondence with Appendix E. The [feature guide](docs/FeatureResponse.md) describes the same propagator and correlated covariance in the observable response.

## Verification

The verification command builds the library and independent complete theorem specifications, tests boundary cases and mathematical-interface guards, and audits transitive axiom dependencies. The foundational dependencies are checked against `Classical.choice`, `Quot.sound`, and `propext`.

The [verification guide](docs/Verification.md) describes fresh project builds, the pinned external cache, local reports, and reproducibility checks. The numerical figures, fitted coefficients, and parameter scans in the paper provide computational illustrations of the analytic results.

## Citation and permissions

Please cite the [manuscript](paper/manuscript.pdf) by Kazuki Ikeda and Yaron Oz when using its results. [`CITATION.cff`](CITATION.cff) provides software and preferred-paper citation metadata. [`paper/source.json`](paper/source.json) records the manuscript identity, source checksums, and theorem labels.

The formalization, manuscript, and figures retain their authorship and rights. External dependencies retain their respective licenses and attribution. [`LICENSE`](LICENSE) states the applicable permission status.

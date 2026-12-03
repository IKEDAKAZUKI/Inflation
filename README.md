# Quantum Memory and Classicality during Inflation

Manuscript, Lean proofs, and numerical calculations accompanying the work by **Kazuki Ikeda and Yaron Oz**.

Inflationary perturbations can approach a limiting covariance while their reduced dynamics retain information about the preparation time. This repository studies that memory through Gaussian quantum channels for coupled curvature and entropy modes. It also examines the modulation of localized features, entanglement transfer during a finite turn, and the accuracy of scalar stochastic descriptions.

[Manuscript](paper/manuscript.pdf) · [Numerical methods](docs/Numerics.md) · [Theorem guide](docs/Theorems.md) · [Modulation proof](docs/Modulation.md) · [Verification](docs/Verification.md) · [Formalization scope](docs/FormalizationScope.md)

## Scientific results

| Topic | Result |
| --- | --- |
| Ultraviolet memory | Convergence to the coupled Bunch–Davies covariance coexists with preparation-time dependence of the reduced channel. A fixed thermal input detects different limiting outputs. |
| Feature modulation | Constant-turn dynamics produce an exact asymptotic law for the relative amplitude of a logarithmic feature envelope. The law is independent of the bare entropy mass, while the mass affects convergence at finite scales. |
| Entanglement transfer and recovery | During a finite turn, the entropy mode retains correlations with an isolated reference. Curvature–reference entanglement subsequently recovers while the continuously evolved curvature state loses purity. |
| Stochastic accuracy | The accuracy of a scalar stochastic approximation depends on the error tolerance, input energy, normalization, and observation interval. The approximation can be accurate before entanglement breaking, while explicit probes can retain errors above tolerance over an interval beginning at entanglement breaking. |

### Constant-turn modulation

For nonzero real turn coupling $r$ and dimensionless bare entropy mass $m=m_{\rm bare}/H\ge0$, the relative envelope amplitude satisfies

$$
\lim_{x_{\rm late}\to0^+}\lim_{x_{\rm feat}\to\infty}
2A_f(x_{\rm late},x_{\rm feat})
=\operatorname{sech}\!\left(\frac{\pi|r|}{2}\right).
$$

Here $x_{\rm feat}=k|\eta_{\rm feat}|$ and $x_{\rm late}=k|\eta_{\rm late}|$ are the dimensionless feature and observation scales. The response vectors define $A_f$, and the leading ultraviolet envelope has mean $\bar f=1/2$, so $2A_f$ measures the relative modulation amplitude. The ultraviolet limit is taken first at fixed observation scale. The [modulation guide](docs/Modulation.md) gives the construction and finite-scale error bound. The [numerical methods](docs/Numerics.md) describe the simultaneous restrictions from the effective-field-theory cutoff, observable period range, convergence time, and absolute signal amplitude. The manuscript's section on the physical range of the modulation law gives the weak-feature bounds and their comparison with observational sensitivity.

<a href="paper/manuscript.pdf"><img src="docs/figures/modulation.png" width="670" alt="Localized curvature-feature response, its logarithmic envelope, and the relative modulation amplitude as a function of turn coupling."></a>

The figure compares a finite-scale response with the asymptotic modulation law. The vector artwork is included with the manuscript.

### Entanglement during a finite turn

The numerical calculations follow an isolated reference, the curvature mode, and the entropy mode throughout the same evolution. Entanglement recovery after an entanglement-breaking interval rules out CP divisibility of the reduced curvature channel. For the benchmark with input occupation $n=0.2$ at the final time $N_f=6$, the sum of the two pairwise logarithmic negativities is approximately $0.208$, while the joint curvature–entropy output has logarithmic negativity approximately $0.867$ with the reference. These values show the importance of correlations accessible to the joint output. Logarithmic negativity across these overlapping bipartitions is nonadditive. The calculation with a purified environment also evaluates a mutual-information identity. [Numerical methods](docs/Numerics.md#finite-turn-entanglement) specifies the background, preparation, and sampling used for these values.

## Repository contents

| Path | Contents |
| --- | --- |
| [`paper/`](paper) | Manuscript PDF, LaTeX, bibliography, and vector figures |
| [`numerics/`](numerics) | Python calculations and saved numerical data |
| [`Inflation/`](Inflation) | Lean library for bosonic channels, ultraviolet limits, feature response, and modulation |
| [`Tests/`](Tests) | Independent theorem specifications, boundary cases, and axiom inspection |
| [`docs/`](docs) | Mathematical guides and reproduction instructions |
| [`scripts/`](scripts) | Verification and figure-export utilities |

## Build and use

Clone the repository to obtain the manuscript and source files.

```sh
git clone https://github.com/IKEDAKAZUKI/Inflation.git
cd Inflation
```

### Numerical calculations

Use Python 3.11 or later, install the dependencies, and follow the commands in [Numerical methods](docs/Numerics.md).

```sh
python3 -m pip install -r requirements.txt
```

The saved data support inspection and plotting of the reported results. The methods guide specifies which commands integrate the dynamics and which reuse saved arrays.

### Lean proofs

Install the Lean toolchain manager [elan](https://github.com/leanprover/elan), then run

```sh
lake exe cache get
lake build
python3 scripts/verify.py
```

The toolchain and Mathlib dependencies are pinned in `lean-toolchain` and `lake-manifest.json`. The public mathematical results are available after

```lean
import Inflation

#check Inflation.ultraviolet_state_channel_limits
#check Inflation.Bosonic.finite_energy_spectral_criterion
#check Inflation.Modulation.physical_modulation_theorem
#check Inflation.Modulation.physical_two_scale_estimate
#check Inflation.Modulation.physical_feature_bounded_strength_remainder
#check Inflation.Modulation.physical_harmonic_envelope_rate
```

The [theorem guide](docs/Theorems.md) maps mathematical topics to declarations. The [formalization scope](docs/FormalizationScope.md) records their hypotheses and relation to the numerical calculations. The [verification guide](docs/Verification.md) explains independent specifications, boundary checks, and transitive axiom inspection.

### Manuscript

See [`paper/README.md`](paper/README.md) for local compilation and Overleaf instructions.

## Citation and permissions

Please cite *Quantum Memory and Classicality during Inflation* by Kazuki Ikeda and Yaron Oz when using these results. [`CITATION.cff`](CITATION.cff) provides citation metadata, and [`paper/source.json`](paper/source.json) records the corresponding source checksums and semantic LaTeX labels.

The manuscript, code, and figures retain their authorship and rights. See [`LICENSE`](LICENSE) for permission terms. External dependencies retain their respective licenses.

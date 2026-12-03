# Numerical calculations

The Python programs evaluate Gaussian channels for coupled curvature and entropy modes and for a coarse-grained spectator field. The calculations accompany *Quantum Memory and Classicality during Inflation* by Kazuki Ikeda and Yaron Oz.

## Installation and conventions

Use Python 3.11 or later. From the repository root, install the tested dependencies with

```bash
python -m pip install -r requirements.txt
```

The calculations use dimensionless canonical quadratures, commutators with $\hbar=1$, and vacuum covariance $I_2/2$. Logarithmic negativity and Gaussian entropies use natural logarithms. For the coupled modes, $x=-k\eta$, $r=2\omega_{\rm turn}/H$, and $m_{\rm bare}/H$ is the entropy mass parameter in the quadratic action with explicit derivative coupling. The corresponding superhorizon mass satisfies $M_s^2=m_{\rm bare}^2+r^2H^2$.

JSON files retain full numerical precision, integration settings, and convergence diagnostics. CSV files provide sampled observables, and NPZ files preserve the arrays used by the plotting program. Decimal values below are rounded for readability. Extrema and parameter maps refer to their specified sampling grids.

Most programs write their outputs beside the script. The ultraviolet-memory program accepts an explicit output path. Running a command again replaces its corresponding result files.

## Ultraviolet channel memory

[operational_uv.py](../numerics/uv_memory/operational_uv.py) evolves the constant-turn Mukhanov–Sasaki propagator and evaluates two explicit sequences of preparation times. The rapid free phase and accumulated curvature–entropy mixing phase are fixed along each sequence. A thermal curvature input with occupation $n=1$ and a vacuum entropy input give two output quadrature distributions.

The benchmark uses $r=2$, $m_{\rm bare}/H=0.3$, and observation time $x=10$. The propagator is integrated to $x=32000$ with DOP853. The recorded homodyne total variation distances are approximately $0.259$ for both finite preparation pairs. They provide an operational lower bound on the trace distance between the corresponding quantum outputs.

```bash
python numerics/uv_memory/operational_uv.py --rtol 1e-10 --tmax 32000 --output numerics/uv_memory/operational_uv_results.json
python numerics/uv_memory/operational_uv.py --rtol 1e-12 --tmax 32000 --output numerics/uv_memory/operational_uv_results_tight.json
```

The absolute tolerance is one hundredth of the relative tolerance. The two files record finite preparation times, output covariances, response determinants, symplectic defects, and estimates of the limiting channels at several integration endpoints. Tolerance refinement changes the finite-pair distances by less than $10^{-8}$.

## Localized curvature features

### Response harmonics

[feature_response.py](../numerics/response/feature_response.py) evaluates ultraviolet response harmonics, the envelope of a localized curvature feature, and the rapidly oscillating first-order power response. Its benchmark uses $r=2$ and $m_{\rm bare}/H=0.3$.

```bash
python numerics/response/feature_response.py
```

The response determinant is sampled over one logarithmic period beginning at each of $x_0=30$ and $x_0=300$, with 1201 nodes per period and observation time $x=10$. Fits include a constant, cosine and sine harmonics in $r\ln x_0$, and a correction proportional to $x_0^{-1}$. The fitted response amplitude is approximately $0.502$.

The feature-envelope calculation uses 400 logarithmic feature scales from $30$ to $30e^{2\pi}$, observed at $x_{\rm late}=0.01$. A separate rapid-oscillation calculation uses 800 equally spaced feature scales in $[100,140]$ and vacuum preparation at $x=5600$.

The peak calculation samples 48 windows of length $\pi$, each with 41 nodes. Window starts run logarithmically from $300$ to $300e^{2\pi}$, the common observation scale is $x_{\rm late}=0.001$, and the vacuum is initialized at twice the largest sampled feature scale. The fit to the maxima of the absolute response coefficient has mean $0.499$, harmonic amplitude $0.0431$, and maximum absolute residual $9.47\times10^{-4}$. A direct-vacuum comparison changes the harmonic amplitude by approximately $0.7\%$.

Outputs are [feature_response_results.json](../numerics/response/feature_response_results.json), [feature_response_peak_data.csv](../numerics/response/feature_response_peak_data.csv), and [feature_response_data.npz](../numerics/response/feature_response_data.npz). Their keys describe ultraviolet response fits, envelope samples, and feature coefficients. Integration tolerances can be set with `--rtol` and `--atol`, and `--tag` changes the output prefix. The default relative and absolute tolerances are $10^{-10}$ and $10^{-12}$. This calculation reaches $x\simeq3.21\times10^5$ and is the longest of the individual response calculations.

### Finite scales and a common observation time

[modulation_regime.py](../numerics/modulation/modulation_regime.py) tests the asymptotic relative modulation $\operatorname{sech}(\pi|r|/2)$ over a finite range of feature scales, with a common physical observation time after the feature.

```bash
python numerics/modulation/modulation_regime.py
```

The benchmark uses $r=1.5$, $m_{\rm bare}/H=0.3$, $100\leq x_{\rm feat}\leq10^4$, and $x_{\rm late}=10^{-7}x_{\rm feat}$. The interval contains approximately 1.1 logarithmic periods, and observation occurs 16.1 e-folds after the feature. The asymptotic relative amplitude is approximately $0.188$.

The grid is the union of 4001 logarithmic nodes across the full interval and 2001 linear nodes in $[100,400]$, giving 6001 unique points. The largest sampled absolute error in $2A_f$ is approximately $0.0177$. Equal logarithmic weights in the harmonic fit give a relative amplitude of $0.188$. Relative and absolute integration tolerances of $2\times10^{-12}$ and $2\times10^{-14}$ are compared with $2\times10^{-10}$ and $2\times10^{-12}$. The program also checks propagation directly at the interval endpoints and advances the observation time by $\ln 10$ e-folds.

The fundamental matrix is set to the identity at $x=1$ to choose a basis of classical solutions. Propagators between physical times are obtained from this common basis.

For fixed physical feature strength $\lambda$, the coupling $g=\lambda/k$ decreases across the wavenumber interval. With $|g(k_{\min})|\leq0.05$, optimization over the turn coupling of the asymptotic envelope modulation amplitude at the highest wavenumber gives bounds of approximately $9.32\times10^{-5}$ over one complete logarithmic period and $6.92\times10^{-6}$ over two periods. The manuscript discusses these amplitudes alongside the feature duration, the effective-field-theory cutoff, and observational resolution.

The program writes [modulation_regime_results.json](../numerics/modulation/modulation_regime_results.json), [modulation_regime_data.csv](../numerics/modulation/modulation_regime_data.csv), and a PDF/PNG summary in the same directory.

## Finite-turn entanglement

### Trajectory and parameter map

[finite_turn_transfer.py](../numerics/entanglement/finite_turn_transfer.py) evolves the coupled system through a smooth turn, forms the reduced curvature channel, and evaluates reference entanglement and state purity.

The trajectory uses $\epsilon=10^{-4}$, peak coupling $r_0=1.2$, bare mass $m_{\rm bare}/H=0.5$, turn onset $N_{\rm on}=-2.5$, turn end $N_{\rm off}=1.5$, and transition width $w=0.3$. The coupled vacuum is prepared at $x_i=250$. Its entropy marginal at $x_\Lambda=20$ defines the independent environment preparation for the channel. The final observation time is $N_f=6$.

```bash
python numerics/entanglement/finite_turn_transfer.py --check
```

The trajectory uses 1201 uniformly spaced e-fold times. The main relative and absolute tolerances are $10^{-11}$ and $10^{-13}$. The `--check` option repeats the trajectory at $2\times10^{-12}$ and $2\times10^{-14}$. Local symplectic transformations improve the conditioning of covariance calculations while preserving logarithmic negativity.

The files `finite_turn_lines.csv` and `finite_turn_lines.npz` contain the response determinant, two curvature-purity curves, curvature–reference negativity for occupations $n=0.2,1,10$, and entropy–reference and joint negativity for $n=0.2$. [finite_turn_summary.json](../numerics/entanglement/finite_turn_summary.json) records the channel parameters, entropy covariance, zero crossings, sampled entanglement values, and numerical diagnostics.

The parameter map covers 41 couplings in $[0.75,1.65]$ and 41 bare masses in $[0.25,0.85]$. Each point uses 701 times and evaluates final curvature–reference negativity at $n=1$.

```bash
python numerics/entanglement/finite_turn_transfer.py --check --grid --grid-size 41 --workers 2
```

The map is stored in `finite_turn_grid.csv` and `finite_turn_grid.npz`. `--grid-size` sets the number of points along each axis, and `--workers` sets the number of parallel processes.

### Reference correlations and environmental purification

[reference_correlations.py](../numerics/entanglement/reference_correlations.py) purifies the entropy preparation with an auxiliary mode $P$. The four-mode covariance is ordered as $S,E,R,P$. The initial state consists of a two-mode squeezed vacuum on $SR$, with occupation $n=0.2$, and a purification on $EP$. Evolution acts on $SE$.

```bash
python numerics/entanglement/reference_correlations.py
```

At the final time, the saved values are

| Quantity | Value |
|---|---:|
| Curvature–reference logarithmic negativity $E_{\mathcal N}(S:R)$ | 0.0658 |
| Entropy–reference logarithmic negativity $E_{\mathcal N}(E:R)$ | 0.142 |
| Sum of the pairwise logarithmic negativities | 0.208 |
| Joint logarithmic negativity $E_{\mathcal N}(SE:R)$ | 0.867 |
| Mutual information $I(R:S)$ | 0.519 |
| Conditional mutual information $I(R:E\mid S)$ | 0.562 |
| Joint mutual information $I(R:SE)$ | 1.081 |

The pairwise negativity sum compares overlapping bipartitions and can exceed the joint value at other times. The joint negativity is conserved under evolution on $SE$. The mutual-information identity

$$
I(R:SE)=I(R:S)+I(R:E\mid S)=2S(R)
$$

counts quantum and classical correlations and quantifies the gain from retaining both output modes. The program checks this identity, the balance involving the purifier, physical symplectic spectra, and conservation of joint negativity. Separate passive beam-splitter examples provide comparisons under specified Gaussian inputs.

Outputs are [reference_correlations.csv](../numerics/entanglement/reference_correlations.csv) and [reference_correlations_results.json](../numerics/entanglement/reference_correlations_results.json). The main trajectory uses 1201 times, with an additional tighter-tolerance endpoint calculation. Identity residuals remain below $5\times10^{-10}$ for the saved trajectory.

### Plotting

The saved trajectory and parameter-map arrays directly generate the finite-turn figure.

```bash
python numerics/entanglement/plot_finite_turn_transfer.py
```

The program writes [paper/figures/finite_turn.pdf](../paper/figures/finite_turn.pdf) and [docs/figures/finite_turn.png](figures/finite_turn.png). The purple dot-dashed curve is the pairwise negativity sum. The script reads the saved arrays, so plotting alone requires no new integrations.

## Stochastic-inflation accuracy

[qsi_numeric_check.py](../numerics/qsi/qsi_numeric_check.py) evaluates the Gaussian channel for the coarse-grained spectator field and compares its field distribution with the slow-mode scalar approximation.

```bash
python numerics/qsi/qsi_numeric_check.py
```

The benchmark uses Hubble units $H=1$, mass ratio $\mu=0.2$, coarse-graining parameter $\sigma_c=0.1$, input occupation bound $n=1$, final observation time $N_{\max}=15$, and normalized Wasserstein tolerance $\eta_W=10^{-3}$. The logarithmic-negativity detection threshold is $\eta_{\mathcal N}=10^{-2}$. A coherent witness uses $n=10$ with the same background and error normalization.

The diffusion matrix is constructed from the Hankel shell amplitudes. The noise covariance is evaluated from the stationary Lyapunov solution, $Y(N)=P-X(N)PX(N)^T$. The saved benchmarks are

| Quantity | Value |
|---|---:|
| Entanglement-breaking time | 0.283 |
| Two-mode squeezed-vacuum detection time | 0.272 |
| Sufficient accuracy time, stationary-rms normalization | 0.0482 |
| Sufficient accuracy time, accumulated-noise normalization | 2.03 |
| Normalized coherent-probe error at entanglement breaking, $n=10$ | $1.29\times10^{-3}$ |

The two accuracy times use different normalizations. The explicit coherent witness supplies a lower bound on the optimized approximation error. The exact upper bounds, input-energy constraint, and observation interval are described in the manuscript under scalar stochastic approximations and error bounds.

Outputs are [qsi_numeric_results.json](../numerics/qsi/qsi_numeric_results.json) and [qsi_numeric_data.csv](../numerics/qsi/qsi_numeric_data.csv). The CSV samples 1001 times between 0.001 and 5, supplemented by the critical times. [probe_sampling.json](../numerics/qsi/probe_sampling.json) specifies a finite search over one coherent and four squeezed probes, using three one-time distributions and one joint distribution. These discrete choices give lower bounds on the continuous supremum over inputs and observation times.

## Coverage of the supplied figures

| Scientific content | Available calculation |
|---|---|
| Finite-turn trajectory, parameter map, and reference entanglement | Complete numerical arrays and plotting program |
| Purified-environment information balance | Four-mode covariance calculation, trajectory data, and identity checks |
| Finite-scale modulation at a common observation time | Full benchmark, refinement checks, data, and summary plot |
| Ultraviolet channel memory | Propagators, explicit thermal-probe outputs, and convergence diagnostics |
| Ultraviolet response and localized-feature harmonics | Response fits, carrier samples, and peak-fit diagnostics |
| Stochastic-inflation accuracy | Scalar benchmark, coherent witness, and finite sampling specification |

The manuscript additionally supplies artwork for the ultraviolet covariance plot, the localized-feature mass scan, and the stochastic-inflation parameter maps. The response and stochastic programs reproduce the numerical diagnostics specified above. The full plotting grids for those additional artwork panels are outside the included numerical calculations.

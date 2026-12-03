# Theorems and manuscript correspondence

All declarations are available after `import Inflation`. This guide identifies
results by their mathematical content and stable source labels. The accompanying
manuscript and source checksums are recorded in [`paper/source.json`](../paper/source.json).
Quadratures are ordered by mode, and the vacuum covariance is $I/2$.
The parenthesized source labels below identify results in `paper/manuscript.tex`
independently of their printed numbering.

## Main theorems

| Mathematical result | Lean declaration |
| --- | --- |
| Entanglement breaking for nonpositive response determinant (`thm:phase_conjugating_eb`) | `Inflation.Bosonic.original_nonpositive_response_all_reference_separable` |
| Ultraviolet covariance convergence and channel periodicity (`thm:uv_state_channel`) | `Inflation.ultraviolet_state_channel_limits` |
| Ordered constant-turn modulation limit (`thm:sech_modulation`, `eq:sech_law`) | `Inflation.Modulation.physical_modulation_theorem` |
| Common finite-scale bound for every strict subgap exponent (`eq:sech_finite_scale_bound`) | `Inflation.Modulation.physical_two_scale_estimate` |
| Correlated feature response for bounded kick strength (`eq:feature_signal`) | `Inflation.Modulation.physical_feature_bounded_strength_remainder` |
| Finite-preparation harmonic envelope (`eq:feature_uv_envelope`) | `Inflation.Modulation.physical_harmonic_envelope_rate` |
| Trace norm of the physical partial transpose (`eq:logarithmic_negativity`) | `Inflation.Bosonic.actual_gaussian_source_log_negativity` |
| Finite-energy spectral criterion for the same output | `Inflation.Bosonic.finite_energy_spectral_criterion` |
| Positive input-Hamiltonian preparation | `Inflation.Bosonic.hamiltonian_energy_spectral_criterion` |
| Entanglement-breaking equivalence at every fixed finite $n>0$ (`eq:finite_energy_eb_equivalence`) | `Inflation.Bosonic.finite_energy_eb_iff` |
| Preparation-dependent BD entropy marginal | `Inflation.Cosmology.retained_environment_periodicity` |
| Inverse-square environmental error | `Inflation.Cosmology.retained_environment_inverse_square` |
| Inverse-linear retained-channel invariant error | `Inflation.Cosmology.retained_environment_period_rate` |
| Common-control parameter-family estimate | `Inflation.Cosmology.uniform_environment_periodicity` |
| Exact BD transport (`eq:exact_bd_surface_consistency`) | `Inflation.general_raw_vacuum_transport` |
| Constant-coupling state and channel limits (`eq:uv_constant_state`, `eq:nontrivial_orbit_main`) | `Inflation.ms_state_channel_separation` |

The entanglement-breaking theorem quantifies over every reference index type and density input in the
concrete trace-class model. The equality case $\det X=0$ includes both nonzero
rank-one response and zero response. The partial transpose in the finite-energy
criterion is the same number-basis operator used by the channel-output
construction. The criterion is exact at each fixed $n>0$. Detection margins
depend on the input energy and channel parameters.

## Physicality and proof scope

For symmetric noise matrices, `physical_iff_noisePSD_and_CPScalar` equates the
Gaussian CP matrix condition with positive-semidefinite noise and the scalar
CP bound. Operational EB and the actual finite-energy test additionally use
the explicitly stated Gaussian Weyl law and physicality. The concrete MS
channels inherit positive trace-preserving reference extensions from their
unitary dilations. The [scope guide](FormalizationScope.md) describes these
interfaces, family assumptions, phase conventions, and numerical calculations.

## Channel constructions

`ActualGaussianWeylLaw` is the action on every complex trace-class input.
`actual_gaussian_retained_dilation` constructs this action from the actual
retained entropy marginal, with $X=A$ and $Y=B\sigma_E B^T$.
`actual_gaussian_all_rank_moment_law` derives finite-energy moment transport.
`ms_gaussian_cp_factorization` derives the Gaussian CP matrix from the environmental uncertainty matrix.

`actual_gaussian_original_split_integral` and
`actual_rank_one_state_weighted_integral` identify the channel output with
normalized measurement-and-preparation integrals. Their positive measurement
weights and prepared densities are proved separately. Rank zero is covered by
`actual_zero_gaussian_replacer`.

## Ultraviolet definitions and quantifiers

`UltravioletData` contains the coefficient functions, the limiting coupling,
the phase base point and the integrable multiplier envelope.
`UltravioletHypotheses` states the oscillatory-tail and integrable-remainder
conditions, local integrability, and the Hamiltonian identity. The more general
`UVKernelData` supports reusable envelope estimates. `UltravioletData.toUV`
instantiates that reusable interface with the exact tails, and
`UltravioletHypotheses.toUVHypotheses` proves all its conditions.

The oscillatory primitive is a limit of finite interval integrals.
`exactOscillatoryTail` is its norm supremum on a half-line. The proof establishes
nonemptiness and boundedness of that supremum set, together with
nonnegativity and antitonicity. The remainder and turn tails are the corresponding
nonnegative integrals. Separate component convergence follows from convergence
of their sum.

`GeneralUVPositiveFrequencyBoundary` independently specifies local absolute
continuity, the a.e. mode equation, and the dressed positive-frequency
limit. Existence and uniqueness identify
the modes with a single normalized fundamental solution and then prove the
covariance formula. `RawPropagatorBoundary` independently specifies the raw
initial-value problem and is identified with $W(x)W(t)^{-1}$.

The ultraviolet theorem uses the same $W$ for state convergence and channel periodicity.
The joint preparation covariance family and fixed environment are independent.
Constants and the preparation threshold precede the universal preparation-time
quantifier. The theorem covers general $r(x)\to r_\infty\ne0$ and general
vanishing initialization errors. The raw coefficient is locally integrable,
solutions are locally absolutely continuous, and the ODE holds almost
everywhere on $x>0$.

The invariant period is $T=2\pi/|r_\infty|$. The conclusions concern
one-period differences of $\tau$, $\det Y$, and $y=\sqrt{\det Y}$.
The single-environment identity $y=\nu_E|1-\tau|$ also controls rank-changing
points. Periodicity is stated for the channel invariants. Background parameters and
the final scale are fixed in this theorem. Uniform bounds over parameter
families require separately uniform hypotheses.

## Constant-coupling state and channel limits

`ms_state_channel_separation` constructs a finite final scale from normalization
of the dressed solution, then holds it fixed while the preparation scale tends
to infinity. Two preparation-phase subsequences have different limiting response
determinants and the same limiting covariance. The proof constructs the final
scale from the normalized dynamics.

## Constant-turn modulation

The response is the normalized Gram amplitude of the curvature row of
$S(\ell,t)=W(\ell)W(t)^{-1}$. The modulation theorem quantifies over every nonzero real
coupling and every nonnegative bare mass, takes the ultraviolet limit first,
and then takes the positive-sided late-time limit.

The analytic structure `Inflation.Modulation.ConnectionData` records the
nonzero endpoint coefficient, adjoint normalization, and late functional of the
same physical flow. `connection_data_exists` constructs it, and
`ordered_modulation_limit_of_connection` assembles the ordered limit. The
[modulation guide](Modulation.md) explains the endpoint, Fourier, pairing, and
sharp stability arguments. The [feature guide](FeatureResponse.md) describes
the correlated-BD kick and its polynomial and harmonic error bounds.

## Proof checking

The proofs use the pinned Lean kernel and Mathlib dependency versions.
`Tests/TheoremStatements.lean` independently states the complete types.
`Tests/Axioms.lean` inspects transitive axiom dependencies of the main results
and important supporting declarations. `Tests/Regression.lean` checks the
boundary cases and defining identities. `scripts/verify.py` runs these checks
and the package's structural safeguards.

## Namespace convention

Directories group mathematical topics. The finite-energy results in
`Gaussian/FiniteEnergy.lean` concern concrete Fock channels and retain the
`Inflation.Bosonic` namespace used by the operator library.

## Retained preparation and uniform families

The [retained-environment guide](RetainedEnvironment.md) follows the actual
BD marginal at each preparation surface. It proves the period-difference estimate, its
constant-turn inverse-linear specialization, and the stronger inverse-square
marginal drift. The family theorem has common constants before the parameter
and observation-scale quantifiers, under the explicit common analytic controls
in `UniformUVHypotheses`.

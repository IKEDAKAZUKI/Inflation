# Manuscript equation coverage

The canonical manuscript snapshot is `paper/manuscript/main.tex`, SHA-256 **`1b9fa81649b3823ca70ec3594360074f25dc40699ba4369c2700b69f47fd7521`**, and contains **179 distinct `eq:` labels**. CI hashes and parses these exact source bytes directly; there is no independently maintained label manifest.

Status meanings: `DEFINED` = object/formula encoded but manuscript derivation not yet proved; `ALGEBRAIC_CORE` = final scalar/algebraic layer proved but semantic derivation incomplete; `DERIVED` = displayed equation/result is derived from prior Lean definitions/hypotheses; `SEMANTICALLY_CLOSED` = paper-level meaning and derivation are closed; `NUMERICAL_PENDING` = requires interval/certificate verification; `PENDING` = mapped target not yet closed.

| Equation label | Status | Lean target |
|---|---|---|
| `eq:eb_definition` | PENDING |  |
| `eq:main_nonimplications` | PENDING |  |
| `eq:box_mode` | PENDING |  |
| `eq:R_vector` | PENDING |  |
| `eq:one_mode_symplectic_form` | DERIVED | Symplectic/Omega |
| `eq:covariance_convention` | PENDING |  |
| `eq:impulse` | PENDING |  |
| `eq:symplectic_blocks` | PENDING |  |
| `eq:response_identity` | PENDING |  |
| `eq:ms_variable` | PENDING |  |
| `eq:single_ms_action` | PENDING |  |
| `eq:standard_ms_equation` | PENDING |  |
| `eq:bd_condition` | PENDING |  |
| `eq:coupled_ms_action` | DEFINED | MS/QuadraticHamiltonian |
| `eq:ms_canonical_momenta` | PENDING |  |
| `eq:coupled_ms_hamiltonian` | DERIVED | MS/QuadraticHamiltonian |
| `eq:ms_quadrature_vector` | PENDING |  |
| `eq:ms_first_order_system` | PENDING |  |
| `eq:ms_fundamental_solution` | PENDING |  |
| `eq:ms_covariance_decomposition` | DERIVED | MS/ChannelDictionary |
| `eq:initial_cross_covariance` | DEFINED | MS/ChannelDictionary |
| `eq:ms_channel_dictionary` | DEFINED | MS/ChannelDictionary |
| `eq:ms_single_field_check` | PENDING |  |
| `eq:entropy_marginal_definition` | PENDING |  |
| `eq:marginal_environment_channel` | DERIVED | Persistent/RetainedEnvironment.modeEnvironment and ms_actual_retained_BD_periodicity (actual independently specified BD entropy marginal) |
| `eq:pure_channel` | PENDING |  |
| `eq:channel_characteristic_definition` | PENDING |  |
| `eq:ms_channel_characteristic` | PENDING |  |
| `eq:gaussian_channel` | PENDING |  |
| `eq:channel_xy_from_blocks` | PENDING |  |
| `eq:ms_channel_cp_factorization` | DERIVED | MS/ChannelDictionary |
| `eq:invariants` | DEFINED | Gaussian/Channel |
| `eq:cp_eb_scalar` | ALGEBRAIC_CORE | Gaussian/EntanglementBreaking |
| `eq:measure_prepare` | PENDING |  |
| `eq:classical_intermediate_statistics` | PENDING |  |
| `eq:dilation_identity` | ALGEBRAIC_CORE | Gaussian/EntanglementBreaking |
| `eq:pure_eb` | PENDING |  |
| `eq:hamiltonian_frequency` | PENDING |  |
| `eq:logarithmic_negativity` | PENDING |  |
| `eq:finite_energy_eb_equivalence` | ALGEBRAIC_CORE | Gaussian/TMSV |
| `eq:uv_quadrature_rescaling` | PENDING |  |
| `eq:ms_generator` | DERIVED | MS/Generator |
| `eq:coupled_ms_second_order` | PENDING |  |
| `eq:beam_splitter_generator` | DEFINED | Persistent/BeamSplitter |
| `eq:tau_cycle` | PENDING |  |
| `eq:free_uv_propagator` | PENDING |  |
| `eq:interaction_picture_definition` | PENDING |  |
| `eq:interaction_generator` | DERIVED | MS/InteractionKernel (actual constant-turn instance) |
| `eq:uv_tail_assumptions` | PENDING |  |
| `eq:uv_one_period_main` | DERIVED | Paper/ReviewV23Spec.originalConcreteMSFamily_checked (actual bounded physical parameters, common constants and cutoff, same raw W and BD modes; general v22 theorem preserved) |
| `eq:initialization_tail` | PENDING |  |
| `eq:state_uv_bound` | DERIVED | Paper/ReviewV23Spec.originalConcreteMSFamily_checked (literal modeCovariance of independent BD modes, common bounded-parameter/final-interval state estimate) |
| `eq:ms_uv_rate_main` | PENDING |  |
| `eq:bd_identification_main` | PENDING |  |
| `eq:exact_bd_surface_consistency` | DERIVED | Paper/ReviewV23Spec.originalConcreteMSFamily_checked (exact positive-domain transport for independent BD modes and same W) |
| `eq:bd_tail_main` | PENDING |  |
| `eq:nontrivial_orbit_main` | DERIVED | Persistent/PhaseSeparation (stronger squared-distance gap) |
| `eq:two_subsequence_state_limits` | DERIVED | MS/ModelBoundary (independent boundary covariance) |
| `eq:two_subsequence_response_limits` | DERIVED | MS/ModelBoundary (actual determinant limits) |
| `eq:marginal_environment_invariant` | DERIVED | Persistent/RetainedEnvironment.retainedFlowY_period_bound (exact same-W dilation with two distinct preparation marginals) |
| `eq:physical_environment_tail_main` | DERIVED | Paper/ReviewV23Spec.originalConcreteMSFamily_checked (actual retained entropy marginal at both times; common 2K^2/t^2 bound) |
| `eq:marginal_environment_rate` | DERIVED | Persistent/RetainedEnvironment.ms_retained_environment_period_isBigO (actual epsilon_E=O(1/x0)) |
| `eq:uv_marginal_environment_main` | DERIVED | Persistent/RetainedEnvironment.ms_actual_retained_BD_periodicity (actual modes and same global propagator) |
| `eq:beam_splitter_rotation_main` | PENDING |  |
| `eq:vacuum_invariance` | PENDING |  |
| `eq:persistent_benchmark` | NUMERICAL_PENDING |  |
| `eq:affine_invariant_distance` | PENDING |  |
| `eq:persistent_nonzero_amplitude` | PENDING |  |
| `eq:tubular_metric` | PENDING |  |
| `eq:background_trajectory` | PENDING |  |
| `eq:finite_turn_profile` | PENDING |  |
| `eq:local_potential` | PENDING |  |
| `eq:potential_coefficients` | PENDING |  |
| `eq:mass_identity` | DERIVED | FiniteTurn/Model |
| `eq:finite_turn_hamiltonian` | PENDING |  |
| `eq:x_of_n_finite` | PENDING |  |
| `eq:finite_roots` | NUMERICAL_PENDING |  |
| `eq:finite_energy_reference` | PENDING |  |
| `eq:curvature_purity` | PENDING |  |
| `eq:qsi_mass_coarse_graining` | PENDING |  |
| `eq:qsi_eb_time` | ALGEBRAIC_CORE | Paper/ConcreteCompletion (exact Gaussian-matrix time set; operator EB separate) |
| `eq:qsi_semigroup_matrices` | DERIVED | QSI/NoiseComposition |
| `eq:qsi_response_determinant` | DERIVED | QSI/ResponseDeterminant |
| `eq:qsi_gaussian_energy_set` | DEFINED | QSI/CoherentProbe (QSIInputAdmissible; constructive coherent instance proved) |
| `eq:qsi_slow_single_exponential` | DERIVED | QSI/SlowNoise; QSI/StochasticAccuracy (actual dynamics and genuine source transport) |
| `eq:qsi_slow_endpoint_max` | DERIVED | QSI/StochasticAccuracy.qsiSlowUpper_sup_eq_endpoint (exact continuous supremum) |
| `eq:qsi_true_vs_upper_main` | DERIVED | QSI/StochasticAccuracy.qsi_true_discrepancy_le_source_sup |
| `eq:qsi_slow_accuracy_time_main` | DERIVED | QSI/AccuracyClock (exact infimum-defined interior clock) |
| `eq:qsi_light_hierarchy` | PENDING |  |
| `eq:qsi_reverse_ordering` | PENDING |  |
| `eq:response_memory_path` | DERIVED | Paper/ResponseMemory |
| `eq:two_by_two_symplectic_identity` | DERIVED | Symplectic/Omega |
| `eq:gaussian_cp_matrix_condition` | DEFINED | Gaussian/CompletePositivity |
| `eq:gaussian_measure_prepare_split` | DERIVED | Gaussian/MeasurePrepare |
| `eq:gaussian_measurement_characteristic` | PENDING |  |
| `eq:tmsv_covariance` | DEFINED | Gaussian/TMSVCovariance; Paper/OperatorSourceBridge.source_tmsv_operator_covariance now derives the actual positive-Schmidt n-parametric input matrix. The displayed signed hyperbolic squeezing reparametrization is a separate source-coordinate obligation. |
| `eq:tmsv_ppt_block` | PENDING |  |
| `eq:tmsv_reference_inverse` | DERIVED | Gaussian/TMSVCovariance |
| `eq:tmsv_schur_complement` | DERIVED | Gaussian/TMSVCovariance |
| `eq:tmsv_ppt_eb_threshold` | ALGEBRAIC_CORE | Gaussian/TMSV |
| `eq:resonant_average` | PENDING |  |
| `eq:beam_splitter_algebra` | DERIVED | Persistent/BeamSplitter |
| `eq:one_period_difference` | PENDING |  |
| `eq:uv_dressing` | DEFINED | Persistent/UVStateChannel |
| `eq:tail_functions` | PENDING |  |
| `eq:raw_to_interaction` | PENDING |  |
| `eq:dressed_propagator` | PENDING |  |
| `eq:covariance_pictures` | PENDING |  |
| `eq:dressing_cancellation` | PENDING |  |
| `eq:dressed_kernel` | PENDING |  |
| `eq:rotated_remainder` | DEFINED | Persistent/UVStateChannel |
| `eq:volterra_finite` | PENDING |  |
| `eq:dressed_primitive` | DEFINED | Persistent/UVStateChannel |
| `eq:uv_multiplier_tail` | PENDING |  |
| `eq:near_identity_factorization` | PENDING |  |
| `eq:near_identity_generator` | DERIVED | Analysis/NearIdentityDressing |
| `eq:near_identity_integrability` | DERIVED | Analysis/NearIdentityDressing |
| `eq:normalized_integrable_solution` | DERIVED | Analysis/VolterraConstruction |
| `eq:integrable_tail_estimate` | DERIVED | Analysis/VolterraSeries |
| `eq:normalized_fundamental_factorization` | PENDING |  |
| `eq:normalized_fundamental_tail` | PENDING |  |
| `eq:dressed_convergence` | ALGEBRAIC_CORE | Persistent/L1UVCompletion.uv_L1_canonical_tail (quantitative pointwise-parameter bounds; common compact-family estimate remains pending) |
| `eq:volterra_infinite` | PENDING |  |
| `eq:sqrt_det_regular_bound` | DERIVED | Persistent/RegularStratum |
| `eq:state_uv_limit` | PENDING |  |
| `eq:state_factorization_proof` | PENDING |  |
| `eq:oscillatory_boundary_sign` | DERIVED | Paper/ReviewV22Spec.originalSharpOscillatoryTail_checked (literal complex kernel, both signs, uniform inverse-square remainder) |
| `eq:ms_oscillatory_tail` | PENDING | Literal six-frequency coordinate expansion remains separate; Paper/ReviewV24Spec.originalActualMSSharp_checked proves the original matrix/old-boundary sharp remainder directly by second matrix integration by parts. |
| `eq:bd_symplectic_normalization` | DERIVED | MS/PositiveFrequencyCovariance |
| `eq:bd_dressed_mode_matrix` | DERIVED | MS/PositiveFrequency; MS/ModelConstruction (tail domain) |
| `eq:free_positive_frequency_matrix` | PENDING |  |
| `eq:bd_mode_volterra` | PENDING |  |
| `eq:bd_mode_rate` | PENDING |  |
| `eq:bd_tail_rate_proof` | DERIVED | MS/BDTail (fixed-parameter raw covariance) |
| `eq:exact_bd_covariance` | PENDING |  |
| `eq:preparation_entropy_tail` | DERIVED | Persistent/UniformRetainedEnvironment.retained_nu_from_pure_covariance_tail (actual pure joint covariance gives stronger quadratic environment tail) |
| `eq:physical_tail_proof` | PENDING |  |
| `eq:asymptotic_phase_family` | DERIVED | Persistent/ActualSubsequences |
| `eq:phase_family_comparison` | PENDING |  |
| `eq:phase_determinant_bounds` | PENDING |  |
| `eq:phase_subsequences` | DERIVED | Persistent/PreparationSubsequences |
| `eq:slow_roll_resonant_phase` | PENDING |  |
| `eq:slow_roll_phase_difference` | PENDING |  |
| `eq:covariant_reduced_action` | PENDING |  |
| `eq:global_metric_completion` | PENDING |  |
| `eq:qsi_lyapunov` | DERIVED | QSI/Drift |
| `eq:qsi_channel` | DEFINED | QSI/Noise |
| `eq:qsi_slow_projector` | PENDING |  |
| `eq:qsi_hamiltonian_quadratures` | PENDING |  |
| `eq:qsi_patch_hamiltonian` | PENDING |  |
| `eq:qsi_conditioned_diffusion` | ALGEBRAIC_CORE | QSI/ShellDiffusion (amplitude/Wronskian bridge; Hankel identity pending) |
| `eq:qsi_channel_cp_integral` | ALGEBRAIC_CORE | QSI/NoiseCP |
| `eq:qsi_stationary_variance` | DERIVED | QSI/SlowNoise (actual mu*Y_QQ limit) |
| `eq:qsi_exact_response` | DERIVED | QSI/SlowResponse (actual exp(A t) and Hamiltonian scale) |
| `eq:qsi_scalar_reduction` | PENDING |  |
| `eq:qsi_protocols` | DEFINED | QSI/FiniteProtocols (all three source rates, initial rows and noise rows; finite laws and bounds derived) |
| `eq:qsi_response_difference` | DERIVED | QSI/SlowResponse (actual fast-only response) |
| `eq:qsi_two_time_response_matrices` | DEFINED | QSI/FiniteProtocols.qsiFiniteResponse (all three protocols; original slow two-time compatibility proved) |
| `eq:qsi_exact_two_time` | DERIVED | QSI/JointLawCovariances.qsiTwoTimeNoise_source_exact |
| `eq:qsi_reduced_two_time` | ALGEBRAIC_CORE | QSI/JointLawCovariances; QSI/FiniteProtocols (slow source closed form and all three finite shared-noise laws; general scalar closed form separate) |
| `eq:qsi_bivariate_laws` | DERIVED | QSI/FiniteProtocols; QSI/FiniteSourceCompatibility (actual shared finite Gaussian laws and source two-time specialization) |
| `eq:qsi_normalized_distances` | DEFINED | QSI/StochasticAccuracy (actual finite W2; both source normalization identities proved for slow comparison) |
| `eq:qsi_true_discrepancy` | DEFINED | QSI/StochasticAccuracy.qsiTrueDiscrepancy (all source inputs and times; slow protocol) |
| `eq:qsi_bivariate_wasserstein` | DERIVED | QSI/GaussianBures.gaussian_bures_two (genuine all-coupling infimum; all 2x2 PSD covariances) |
| `eq:qsi_coupling_error` | DERIVED | QSI/CrossProtocolResolvent.qsiProtocolNoiseError_resolvent (same actual integral; all three protocols; physical invertibility and source order) |
| `eq:qsi_w2_certificate` | DERIVED | QSI/FiniteProtocols.qsi_finite_protocol_transport (literal Euclidean operator norm; all three protocols) |
| `eq:qsi_one_time_upper` | DERIVED | QSI/FiniteAccuracy.qsiProtocolUpperSq (actual source response/noise integrals and finite-family sum upper bound) |
| `eq:qsi_u2_reduction` | ALGEBRAIC_CORE | QSI/FiniteAccuracy; QSI/StochasticAccuracy (general sum-of-U bound and original slow two-time normalized estimate) |
| `eq:qsi_generic_upper_discrepancy` | DEFINED | QSI/AccuracyClock; QSI/StochasticAccuracy (source continuous supremum, exact slow endpoint value) |
| `eq:qsi_accuracy_time_definition` | DERIVED | QSI/AccuracyClock (ENNReal infimum; suffix-supremum equivalence) |
| `eq:qsi_fast_left` | PENDING |  |
| `eq:qsi_fast_error` | DERIVED | QSI/SlowResponse; QSI/SlowNoise; QSI/OneTimeGaussian (actual dynamics and joint-law coupling) |
| `eq:qsi_slow_coefficients` | DERIVED | QSI/SlowNoise; QSI/StochasticAccuracy (physical stationary normalization and actual source accuracy) |
| `eq:qsi_coherent_probe` | DERIVED | QSI/CoherentProbe (source admissibility, energy and common stacked maximizer) |
| `eq:qsi_squeezed_probes` | PENDING |  |
| `eq:qsi_probe_rotation` | PENDING |  |
| `eq:qsi_mtime_proof` | ALGEBRAIC_CORE | QSI/FiniteProtocols; QSI/FiniteAccuracy (spectral norm, separate row bound and sum of source numerators; final source sqrt-J bound also proved) |
| `eq:qsi_mtime_bound` | DERIVED | QSI/FiniteAccuracy.qsi_finite_stationary_window_bound (all finite J>=1 and all three protocols; no path-space claim) |
| `eq:qsi_instantaneous_variance` | PENDING |  |


## Current scope note

Review v24 preserves every previously established physical MS/BD, retained
environment and actual input/PT result. New derived prose claims register
the typed trace-class domain and basis independence, actual TMSV quadrature
forms/cross moments and n-parametric input covariance, actual isotropic
reference excitation, two independent cutoff limits, normal unitary maps
and concrete arbitrary-reference phase outputs, signed geometric spectral
operators, and the actual old-kernel/old-boundary sharp matrix remainder.

The matrix sharp bound is proved by a direct second integration by parts;
the literal six-frequency expansion label is not silently marked complete.
The input matrix is derived in positive-Schmidt n coordinates; the original
signed hyperbolic squeezing-coordinate statement is not claimed from that
identity alone. The actual channel-output specialization has Y=0, and does
not close generic noisy Gaussian/MS/QSI output or all-reference EB claims.
General trace-class Banach/ideal/density, Weyl/POVM/partial-trace realization,
integer Hankel, finite-turn geometry and actual numerical/figure certificates
remain subject to separate acceptance conditions.
See FORMALIZATION_STATUS.md and paper/REVIEW_V24_ACCEPTANCE.json.

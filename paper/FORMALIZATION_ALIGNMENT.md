# Formalization-aligned revision notes

This revision reorganizes the manuscript's mathematical statements so that the paper hierarchy reflects the planned Lean4 dependency structure without exposing every formalization helper lemma in the main text.

## Main-text hierarchy

### Section II
- Proposition 1 (`prop:ms_gaussian_cptp`): symplectic curvature--entropy dilation induces a Gaussian CPTP curvature channel, with `X=A` and `Y=B sigma_E B^T`.
- Proposition 2 (`prop:one_mode_cp_eb`): scalar complete-positivity and entanglement-breaking characterization for a one-mode Gaussian map.
- Theorem 1 (`thm:phase_conjugating_eb`): `det X <= 0` implies entanglement breaking.
- Proposition 3 (`prop:finite_energy_eb`): finite-energy TMSV logarithmic negativity vanishes exactly when the one-mode Gaussian channel is entanglement breaking.

### Section III
- Theorem 2 (`thm:uv_state_channel`): generic ultraviolet asymptotic theorem. The theorem states explicit decomposition/tail hypotheses and constructs a limiting covariance before identifying it with Bunch--Davies.
- Proposition 4 (`prop:ms_uv_hypotheses`): the persistent-coupling Mukhanov--Sasaki generator satisfies the hypotheses of Theorem 2, with epsilon_UV = O(x_0^{-1}).
- Proposition 5 (`prop:bd_identification`): the limiting covariance equals the coupled Bunch--Davies covariance, together with exact preparation-surface consistency and the Bunch--Davies ultraviolet tail.
- Theorem 3 (`thm:state_channel_nonconvergence`): two explicit ultraviolet preparation subsequences have the same Bunch--Davies covariance limit but distinct response-determinant limits.
- Proposition 6 (`prop:marginal_environment_periodicity`): periodicity estimate for the channel with the Bunch--Davies entropy marginal fixed.

### Section IV
- Proposition 7 (`prop:eb_revival_cp_indivisible`): entanglement-breaking followed by a later non-entanglement-breaking channel excludes CP divisibility.
- The numerical finite-turn roots, negativity, and purity values remain explicitly numerical. They have not been promoted to certified interval theorems before Lean/interval certificates exist.

### Section V
- Proposition 8 (`prop:qsi_semigroup`): QSI patch channels form a CPTP semigroup and det X(N)=exp(-3N).
- Corollary 1 (`cor:qsi_eb_persistence`): once the QSI patch channel becomes entanglement breaking, it remains so.
- Proposition 9 (`prop:qsi_slow_bound`): analytic slow-reduction Wasserstein upper bound and endpoint maximum.
- Corollary 2 (`cor:qsi_accuracy_time`): analytic tolerance-crossing formula including endpoint cases.
- Proposition 10 (`prop:qsi_opposite_orderings`): explicit parameter choices realize both orderings of stochastic-accuracy and entanglement-breaking times.
- Corollary 3 (`cor:qsi_open_orderings`): strict orderings persist locally under continuous parameter dependence.
- Corollary 4 (`cor:main_nonimplications`): bundles the four concrete nonimplications stated in the Introduction.

## Appendix hierarchy

Appendix A separates the 2x2 symplectic identity, the scalar CP/EB proof, the constructive Gaussian measure-and-prepare realization, and the finite-energy TMSV proof.

Appendix B separates beam-splitter algebra, the normalized fundamental matrix/Volterra-at-infinity proposition, the proof of Theorem 2, the uniform oscillatory-tail lemma and verification of the Mukhanov--Sasaki UV hypotheses, Bunch--Davies identification, marginal-environment periodicity, the proof of Theorem 3 via explicit preparation subsequences, and the slow-roll period proposition.

Appendix C contains a proposition giving a smooth global completion and a corollary that it preserves the background and linearized Mukhanov--Sasaki dynamics on the relevant interval.

Appendix D contains explicit proofs of the QSI semigroup proposition, the slow-reduction bound, and the accuracy-time corollary.

## Formalization policy

The paper includes only the statements needed for mathematical readability. Lean4 may split these results into additional helper lemmas for matrix identities, oscillatory primitives, Volterra estimates, and numerical certificates. Those Lean helper lemmas should not be mirrored one-for-one in the manuscript.

Numerical claims have deliberately not been rephrased as machine-certified interval statements until the corresponding Lean/certificate layer exists.

## Review v26 operator connection

The closed-separability/PPT implication and actual local-channel EB
post-processing argument are now proved on the true trace-class domain. The
concrete pure-loss instance has an all-reference EB/zero criterion and actual
composition obstruction. These support, but do not by themselves complete,
the general Gaussian finite-energy theorem or instantiate the paper's MS/QSI
and finite-turn channel families. No manuscript/provenance bytes were changed.

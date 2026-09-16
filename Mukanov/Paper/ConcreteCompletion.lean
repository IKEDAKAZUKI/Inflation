import Mukanov.MS.BDTail
import Mukanov.Persistent.PhysicalUV
import Mukanov.QSI.StationaryPhysical
import Mukanov.Gaussian.PolynomialWitness

/-! ## PositiveScale -/

namespace Mukanov
open Filter Topology Set MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder

/-- The concrete coefficient is continuous away from the singular endpoint. -/
theorem msGenerator_continuous (r m2 : ℝ) :
    ContinuousOn (fun x => msGenerator x r m2) (Ioi 0) := by
  intro x hx
  have hn : x ≠ 0 := ne_of_gt hx
  have hn2 : x^2 ≠ 0 := pow_ne_zero 2 hn
  have hc : ContinuousAt (fun u => msGenerator u r m2) x := by
    apply continuousAt_pi.mpr; intro i
    apply continuousAt_pi.mpr; intro j
    rcases i with ⟨im,iq⟩; rcases j with ⟨jm,jq⟩
    fin_cases im <;> fin_cases iq <;> fin_cases jm <;> fin_cases jq <;>
      simp [msGenerator, fromBlocks, Mat2.ofEntries, hn] <;> fun_prop
  exact hc.continuousWithinAt

/-- Transpose-form Hamiltonian identity for the same raw MS coefficient. -/
theorem msGenerator_hamiltonian (x r m2 : ℝ) :
    (msGenerator x r m2).transpose * omega4 + omega4 * msGenerator x r m2 = 0 := by
  ext i j
  rcases i with ⟨im, iq⟩; rcases j with ⟨jm, jq⟩
  fin_cases im <;> fin_cases iq <;> fin_cases jm <;> fin_cases jq <;>
    simp [msGenerator, fromBlocks, omega4, Mat2.ofEntries, Mat2.omega,
      Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;> ring

/-- Concrete MS state and channel estimates at every positive final scale.
All coefficient hypotheses are derived from the parameters. A fixed physical
mixed environment is retained, and finite-time CP belongs to the same flow. -/
theorem ms_physical_state_channel_positive_scale {r m2 xStar ell : ℝ}
    (hr : r ≠ 0) (he : 0 < ell) (hs : ell ≤ xStar)
    (Sigma : ℝ → Mat4) (eps : ℝ → ℝ)
    (hIn : ∀ t ≥ ell, ‖Sigma t - (1/2 : ℝ) • (1 : Mat4)‖ ≤ eps t)
    (hEps : Tendsto eps atTop (𝓝 0))
    (VE : Mat2) (hsVE : VE.IsSymm) (hqVE : IsQuantumCovariance VE)
    (x : ℝ) (hx : 0 < x) :
    let d := msUVData r m2 xStar ell
    ∃ c : ℝ, ∃ W : ℝ → Mat4, 0 < c ∧ c < x ∧ c ≤ msTailCutoff r ell ∧
      (∀ u > c, HasDerivAt W (msGenerator u r m2 * W u) u) ∧
      (∀ u > c, IsPaperSymplectic (W u)) ∧
      (∀ u > msTailCutoff r ell, W u = msCanonicalW (m2 := m2) hr he hs u) ∧
      UVStateChannelConclusion d (constructedUVData W Sigma VE eps) x ∧
      (covariance4Uncertainty (symplecticVacuumCovariance (W x))).PosSemidef ∧
      (∀ t > c, (covariance4Uncertainty (Sigma t)).PosSemidef →
        (covariance4Uncertainty ((constructedUVData W Sigma VE eps).covariance x t)).PosSemidef) ∧
      Tendsto (fun t => (constructedUVData W Sigma VE eps).covariance x t) atTop
        (𝓝 (symplecticVacuumCovariance (W x))) ∧
      (∀ᶠ t in atTop,
        |Real.sqrt (Matrix.det (flowNoise W VE x (periodShift d.rInf t))) -
          Real.sqrt (Matrix.det (flowNoise W VE x t))| ≤
          (environmentSymplecticEigenvalue VE *
            (8 * uvLinearConstant (msMultiplierConstant r m2 ell) * ‖W x‖^2)) * d.epsUV t) ∧
      (∀ t > c, (msGaussianCPMatrix (systemBlock (fundamentalFlow W x t))
        (environmentBlock (fundamentalFlow W x t)) VE).PosSemidef) := by
  have hcRaw : ContinuousOn (msUVData r m2 xStar ell).rawGenerator (Ioi 0) := by
    change ContinuousOn (fun u => (msUVData r m2 xStar ell).rawGenerator u) (Ioi 0)
    simpa only [msUVData_rawGenerator] using msGenerator_continuous r m2
  have hRaw : ∀ u > 0, ((msUVData r m2 xStar ell).rawGenerator u).transpose * omega4 +
      omega4 * (msUVData r m2 xStar ell).rawGenerator u = 0 := by
    intro u _
    simpa only [msUVData_rawGenerator] using msGenerator_hamiltonian u r m2
  simpa only [msUVData_rawGenerator, msCanonicalW, msCanonicalF] using
    (uv_physical_state_channel (msUV_hypotheses hr he hs)
      (msTailCutoff_gt r ell).le (msUV_primitive_small hr he hs)
      (msUV_remainder_measurable hr he hs)
      ((msUV_transformed_continuous hr he hs).aestronglyMeasurable measurableSet_Ici)
      ((msUV_oscillation_continuous r m2 ell (he.trans_le hs)).mono (Ioi_subset_Ioi he.le))
      ((msUV_transformed_continuous hr he hs).mono Ioi_subset_Ici_self)
      (fun u _ => msUV_kernel_hamiltonian r m2 xStar ell u)
      (msUV_theta_continuous r m2 xStar ell he) hcRaw hRaw
      Sigma eps hIn hEps VE hsVE hqVE x hx)

/-- The finite continuation cutoff does not change the actual MS solution. -/
theorem ms_positive_scale_extensions_agree {r m2 a c e : ℝ} {W V T : ℝ → Mat4}
    (hW : ∀ x > c, HasDerivAt W (msGenerator x r m2 * W x) x)
    (hV : ∀ x > e, HasDerivAt V (msGenerator x r m2 * V x) x)
    (hsW : ∀ x > c, IsPaperSymplectic (W x))
    (hWT : ∀ x > a, W x = T x) (hVT : ∀ x > a, V x = T x) :
    ∀ x > max c e, W x = V x := by
  exact raw_extensions_agree hW hV hsW
    (fun x _ => msGenerator_hamiltonian x r m2)
    (fun x hx => (hWT x hx).trans (hVT x hx).symm)

end Mukanov

/-! ## BoundaryContinuation -/

namespace Mukanov
open Filter Topology Set
open scoped Matrix.Norms.L2Operator ComplexOrder

/-- Entrywise complex equations transport to real matrix equations without
assuming a boundary value or differentiating a rectangular matrix product. -/
theorem modeRealification_ode {K : ℝ → Mat4} {N : ℝ → PositiveModes} {x : ℝ}
    (hN : ∀ i j, HasDerivAt (fun t => N t i j) ((complexify4 (K x) * N x) i j) x) :
    HasDerivAt (fun t => modeRealification (N t)) (K x * modeRealification (N x)) x := by
  rw [← modeRealification_mul]
  apply hasDerivAt_pi.mpr; intro i
  apply hasDerivAt_pi.mpr; intro j
  rcases j with ⟨m,q⟩
  fin_cases q
  · exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hN i m)).const_mul _
  · exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (hN i m)).const_mul _

set_option maxHeartbeats 1000000 in
/-- Independently specified modes have at most one raw continuation on the
common physical domain. Equality of covariances is a conclusion of mode equality. -/
theorem ms_raw_mode_extension_unique {r m2 xStar ell c e : ℝ}
    (hr : r ≠ 0) (he : 0 < ell) (hs : ell ≤ xStar)
    {W : ℝ → Mat4}
    (hW : ∀ u > c, HasDerivAt W (msGenerator u r m2 * W u) u)
    (hSymp : ∀ u > c, IsPaperSymplectic (W u))
    (hTail : ∀ u > msTailCutoff r ell, W u = msCanonicalW (m2 := m2) hr he hs u)
    {M N : ℝ → PositiveModes}
    (hM : PositiveFrequencyBoundary
      (fun u => (msUVData r m2 xStar ell).KoscRot u + (msUVData r m2 xStar ell).KremRot u)
      (msTailCutoff r ell) M)
    (hN : ∀ u > e, ∀ i j, HasDerivAt (fun t => N t i j)
      ((complexify4 (msGenerator u r m2) * N u) i j) u)
    (hNTail : ∀ u > msTailCutoff r ell,
      N u = complexify4 ((msUVData r m2 xStar ell).rawFrame u) * M u) :
    ∀ x > max c e, N x = complexify4 (W x) * positiveFrequencyFrame ∧
      modeCovariance (N x) = symplecticVacuumCovariance (W x) := by
  have hf := msCanonicalF_spec (m2 := m2) hr he hs
  have hm := positiveFrequency_boundary_unique hf.2.1
    (fun u _ => msUV_kernel_hamiltonian r m2 xStar ell u) hf.1 hM
  have ht : ∀ u > msTailCutoff r ell, W u = modeRealification (N u) := by
    intro u hu
    rw [hNTail u hu, hm u hu, ← Matrix.mul_assoc, ← complexify4_mul,
      modeRealification_of_real, hTail u hu]
    rfl
  have heq := raw_extensions_agree hW (fun u hu => modeRealification_ode (K := fun v => msGenerator v r m2) (N := N) (x := u) (hN u hu))
    hSymp (fun u _ => msGenerator_hamiltonian u r m2) ht
  intro x hx
  have hid : N x = complexify4 (W x) * positiveFrequencyFrame := by
    rw [heq x hx, modes_reconstruct]
  exact ⟨hid, by rw [hid, positiveFrequency_covariance]⟩

/-- An independent boundary mode has an actual raw continuation on each
constructed positive-scale domain. This discharges non-vacuity separately. -/
theorem ms_raw_mode_extension_exists {r m2 xStar ell c : ℝ}
    (hr : r ≠ 0) (he : 0 < ell) (hs : ell ≤ xStar) {W : ℝ → Mat4}
    (hW : ∀ u > c, HasDerivAt W (msGenerator u r m2 * W u) u)
    (hTail : ∀ u > msTailCutoff r ell, W u = msCanonicalW (m2 := m2) hr he hs u)
    {M : ℝ → PositiveModes}
    (hM : PositiveFrequencyBoundary
      (fun u => (msUVData r m2 xStar ell).KoscRot u + (msUVData r m2 xStar ell).KremRot u)
      (msTailCutoff r ell) M) :
    ∃ N : ℝ → PositiveModes,
      (∀ u > c, ∀ i j, HasDerivAt (fun t => N t i j)
        ((complexify4 (msGenerator u r m2) * N u) i j) u) ∧
      (∀ u > msTailCutoff r ell,
        N u = complexify4 ((msUVData r m2 xStar ell).rawFrame u) * M u) ∧
      (∀ u, modeCovariance (N u) = symplecticVacuumCovariance (W u)) := by
  refine ⟨fun u => complexify4 (W u) * positiveFrequencyFrame, ?_, ?_,
    fun u => positiveFrequency_covariance (W u)⟩
  · intro u hu
    have hh := modesOfRealCLM.hasFDerivAt.comp_hasDerivAt u (hW u hu)
    have hd : HasDerivAt (fun t => complexify4 (W t) * positiveFrequencyFrame)
        (complexify4 (msGenerator u r m2) * (complexify4 (W u) * positiveFrequencyFrame)) u := by
      simpa only [Function.comp_def, modesOfRealCLM_apply, complexify4_mul, Matrix.mul_assoc] using hh
    exact fun i j => hasDerivAt_pi.mp (hasDerivAt_pi.mp hd i) j
  · intro u hu
    have hf := msCanonicalF_spec (m2 := m2) hr he hs
    have hm := positiveFrequency_boundary_unique hf.2.1
      (fun v _ => msUV_kernel_hamiltonian r m2 xStar ell v) hf.1 hM u hu
    change complexify4 (W u) * positiveFrequencyFrame = _
    rw [hTail u hu, hm]
    simp only [msCanonicalW, restoredFundamental, complexify4_mul, Matrix.mul_assoc]

end Mukanov

namespace Mukanov
open Filter Topology Set
open scoped Matrix.Norms.L2Operator ComplexOrder

/-- Concrete positive-scale state convergence to any independently specified
BD mode, with the quantitative channel and CP claims on the very same flow. -/
theorem ms_positive_scale_independent_bd {r m2 xStar ell : ℝ}
    (hr : r ≠ 0) (he : 0 < ell) (hs : ell ≤ xStar)
    (Sigma : ℝ → Mat4) (eps : ℝ → ℝ)
    (hIn : ∀ t ≥ ell, ‖Sigma t - (1/2 : ℝ) • (1 : Mat4)‖ ≤ eps t)
    (hEps : Tendsto eps atTop (𝓝 0))
    (VE : Mat2) (hsVE : VE.IsSymm) (hqVE : IsQuantumCovariance VE)
    {M : ℝ → PositiveModes}
    (hM : PositiveFrequencyBoundary
      (fun u => (msUVData r m2 xStar ell).KoscRot u + (msUVData r m2 xStar ell).KremRot u)
      (msTailCutoff r ell) M) (x : ℝ) (hx : 0 < x) :
    ∃ c : ℝ, ∃ W : ℝ → Mat4, ∃ N : ℝ → PositiveModes,
      0 < c ∧ c < x ∧ c ≤ msTailCutoff r ell ∧
      (∀ u > c, HasDerivAt W (msGenerator u r m2 * W u) u) ∧
      (∀ u > c, IsPaperSymplectic (W u)) ∧
      (∀ u > msTailCutoff r ell, W u = msCanonicalW (m2 := m2) hr he hs u) ∧
      (∀ u > c, ∀ i j, HasDerivAt (fun t => N t i j)
        ((complexify4 (msGenerator u r m2) * N u) i j) u) ∧
      (∀ u > msTailCutoff r ell,
        N u = complexify4 ((msUVData r m2 xStar ell).rawFrame u) * M u) ∧
      (∀ u, modeCovariance (N u) = symplecticVacuumCovariance (W u)) ∧
      UVStateChannelConclusion (msUVData r m2 xStar ell) (constructedUVData W Sigma VE eps) x ∧
      Tendsto (fun t => fundamentalFlow W x t * Sigma t * (fundamentalFlow W x t).transpose)
        atTop (𝓝 (modeCovariance (N x))) ∧
      (∀ t > c, (msGaussianCPMatrix (systemBlock (fundamentalFlow W x t))
        (environmentBlock (fundamentalFlow W x t)) VE).PosSemidef) := by
  obtain ⟨c,W,hc0,hcx,hca,hd,hsy,ht,hu,_hq,_htrans,hlim,_hamp,hcp⟩ :=
    ms_physical_state_channel_positive_scale hr he hs Sigma eps hIn hEps VE hsVE hqVE x hx
  obtain ⟨N,hn,hnt,hcov⟩ := ms_raw_mode_extension_exists hr he hs hd ht hM
  refine ⟨c,W,N,hc0,hcx,hca,hd,hsy,ht,hn,hnt,hcov,hu,?_,hcp⟩
  rw [hcov x]
  exact hlim

end Mukanov

/-! ## RawBoundary -/

namespace Mukanov
open Filter Topology Set
open scoped Matrix.Norms.L2Operator ComplexOrder

/-- Raw MS boundary specification: neither a fundamental matrix nor a
covariance is an input. Dressing uses the actual free and beam-splitter frame. -/
def RawPositiveFrequencyBoundary (r m2 xStar ell c : ℝ) (N : ℝ → PositiveModes) : Prop :=
  (∀ u > c, ∀ i j, HasDerivAt (fun t => N t i j)
    ((complexify4 (msGenerator u r m2) * N u) i j) u) ∧
  Tendsto (fun u => complexify4 (((msUVData r m2 xStar ell).rawFrame u)⁻¹) * N u)
    atTop (𝓝 positiveFrequencyFrame)

/-- Transport an independently normalized dressed tail to the raw boundary. -/
theorem ms_raw_mode_dressed_limit {r m2 xStar ell a : ℝ} {M N : ℝ → PositiveModes}
    (hM : Tendsto M atTop (𝓝 positiveFrequencyFrame))
    (hTail : ∀ u > a, N u = complexify4 ((msUVData r m2 xStar ell).rawFrame u) * M u) :
    Tendsto (fun u => complexify4 (((msUVData r m2 xStar ell).rawFrame u)⁻¹) * N u)
      atTop (𝓝 positiveFrequencyFrame) := by
  apply hM.congr'
  filter_upwards [eventually_gt_atTop a] with u hu
  rw [hTail u hu, ← Matrix.mul_assoc, ← complexify4_mul,
    paperSymplectic_inv_mul (uv_rawFrame_symplectic (msUVData r m2 xStar ell) u),
    complexify4_one]
  simp only [Matrix.one_mul]

set_option maxHeartbeats 1000000 in
/-- Raw positive-frequency data, not tail equality, determines the mode on the
whole common physical domain. The inverse-product derivative is entirely real. -/
theorem ms_raw_boundary_unique {r m2 xStar ell c e : ℝ}
    (hr : r ≠ 0) (he : 0 < ell) (hs : ell ≤ xStar) {W : ℝ → Mat4}
    (hW : ∀ u > c, HasDerivAt W (msGenerator u r m2 * W u) u)
    (hSymp : ∀ u > c, IsPaperSymplectic (W u))
    (hTail : ∀ u > msTailCutoff r ell, W u = msCanonicalW (m2 := m2) hr he hs u)
    {N : ℝ → PositiveModes} (hN : RawPositiveFrequencyBoundary r m2 xStar ell e N) :
    ∀ x > max c e, N x = complexify4 (W x) * positiveFrequencyFrame ∧
      modeCovariance (N x) = symplecticVacuumCovariance (W x) := by
  let R : ℝ → Mat4 := fun u => modeRealification (N u)
  let J : ℝ → Mat4 := fun u => (W u)⁻¹ * R u
  have hcx {u : ℝ} (hu : u ∈ Ioi (max c e)) : c < u := (le_max_left c e).trans_lt hu
  have hex {u : ℝ} (hu : u ∈ Ioi (max c e)) : e < u := (le_max_right c e).trans_lt hu
  have hd : ∀ u ∈ Ioi (max c e), HasDerivAt J (0 : Mat4) u := by
    intro u hu
    have hh := (symplectic_inverse_hasDerivAt (F := W) (K := fun v => msGenerator v r m2) (a := c) (x := u) hSymp (hcx hu) (hW u (hcx hu))
      (msGenerator_hamiltonian u r m2)).mul (modeRealification_ode (K := fun v => msGenerator v r m2) (N := N) (x := u) (hN.1 u (hex hu)))
    have hz : -((W u)⁻¹ * msGenerator u r m2) * R u +
        (W u)⁻¹ * (msGenerator u r m2 * R u) = 0 := by noncomm_ring
    change HasDerivAt ((fun v => (W v)⁻¹) * R) (0 : Mat4) u
    change HasDerivAt ((fun v => (W v)⁻¹) * R) _ u at hh
    rw [hz] at hh
    exact hh
  have hc : ∀ u ∈ Ioi (max c e), ∀ v ∈ Ioi (max c e), J u = J v := by
    intro u hu v hv
    exact isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi (max c e)).isPreconnected
      (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hd z hz).deriv) hu hv
  have hf := msCanonicalF_spec (m2 := m2) hr he hs
  have hi := normalized_symplectic_inverse_tendsto hf.2.2.1 hf.1
  have hn : Tendsto (fun u => ((msUVData r m2 xStar ell).rawFrame u)⁻¹ * R u)
      atTop (𝓝 (1 : Mat4)) := by
    simpa only [Function.comp_def, modeRealificationCLM_apply, modeRealification_frame,
      modeRealification_mul] using
      (modeRealificationCLM.continuous.tendsto positiveFrequencyFrame).comp hN.2
  have ht : Tendsto J atTop (𝓝 (1 : Mat4)) := by
    have hp : Tendsto (fun u => (msCanonicalF (m2 := m2) hr he hs u)⁻¹ *
        (((msUVData r m2 xStar ell).rawFrame u)⁻¹ * R u)) atTop (𝓝 (1 : Mat4)) := by
      simpa only [one_mul] using hi.mul hn
    apply hp.congr'
    filter_upwards [eventually_gt_atTop (msTailCutoff r ell)] with u hu
    dsimp only [J]
    rw [hTail u hu]
    simp only [msCanonicalW, restoredFundamental, Matrix.mul_inv_rev, Matrix.mul_assoc]
  intro x hx
  have hconst : Tendsto J atTop (𝓝 (J x)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (max c e)] with u hu
    exact hc x hx u hu
  have hJ : J x = 1 := tendsto_nhds_unique hconst ht
  have hh := congrArg (fun A : Mat4 => W x * A) hJ
  change W x * ((W x)⁻¹ * R x) = W x * 1 at hh
  rw [← mul_assoc, paperSymplectic_mul_inv (hSymp x (hcx hx)), one_mul, mul_one] at hh
  have hid : N x = complexify4 (W x) * positiveFrequencyFrame := by
    rw [← hh]
    exact (modes_reconstruct (N x)).symm
  exact ⟨hid, by rw [hid, positiveFrequency_covariance]⟩

/-- Non-vacuity of the raw boundary problem at every positive final scale.
Only model parameters are supplied; the mode and its continuation are constructed. -/
theorem ms_raw_boundary_exists {r m2 xStar ell : ℝ}
    (hr : r ≠ 0) (he : 0 < ell) (hs : ell ≤ xStar) (x : ℝ) (hx : 0 < x) :
    ∃ c : ℝ, ∃ W : ℝ → Mat4, ∃ N : ℝ → PositiveModes,
      0 < c ∧ c < x ∧ c ≤ msTailCutoff r ell ∧
      (∀ u > c, HasDerivAt W (msGenerator u r m2 * W u) u) ∧
      (∀ u > c, IsPaperSymplectic (W u)) ∧
      (∀ u > msTailCutoff r ell, W u = msCanonicalW (m2 := m2) hr he hs u) ∧
      RawPositiveFrequencyBoundary r m2 xStar ell c N ∧
      (∀ u, modeCovariance (N u) = symplecticVacuumCovariance (W u)) := by
  let a := msTailCutoff r ell
  let c := min a (x/2)
  have ha : 0 < a := he.trans (msTailCutoff_gt r ell)
  have hc : 0 < c := lt_min ha (by positivity)
  have hca : c ≤ a := min_le_left _ _
  have hcx : c < x := (min_le_right _ _).trans_lt (by linarith)
  obtain ⟨W,hd,hsy,ht⟩ := hamiltonian_fundamental_extend hc hca
    (show a < a+1 by linarith) (msGenerator_continuous r m2)
    (fun u _ => msGenerator_hamiltonian u r m2)
    (fun u hu => msCanonicalW_ode hr he hs hu)
    (fun u hu => msCanonicalW_symplectic hr he hs hu)
  have hM := msCanonical_positiveFrequency (m2 := m2) hr he hs
  obtain ⟨N,hn,hnt,hcov⟩ := ms_raw_mode_extension_exists hr he hs hd ht hM
  exact ⟨c,W,N,hc,hcx,hca,hd,hsy,ht,⟨hn,ms_raw_mode_dressed_limit hM.2 hnt⟩,hcov⟩

end Mukanov

/-! ## EBOnset -/

namespace Mukanov
open Filter Topology Set
open scoped Matrix.Norms.L2Operator ComplexOrder

/-- Root-free Gaussian threshold along the actual QSI noise integral. -/
noncomputable def qsiEBWitness (mu a b c N : ℝ) : ℝ :=
  (1 + Real.exp (-3*N))^2 - 4 * Matrix.det (qsiNoise mu N (qsiDiffusionMatrix a b c))

theorem qsiEBWitness_eq (mu a b c N : ℝ) :
    gaussianWitness (qsiPatchGaussianData mu N (qsiDiffusionMatrix a b c)
      (qsiDiffusionMatrix_isSymm a b c)) = qsiEBWitness mu a b c N := by
  change (1 + Matrix.det (qsiXMatrix mu N))^2 -
    4 * Matrix.det (qsiNoise mu N (qsiDiffusionMatrix a b c)) = _
  rw [qsiXMatrix_det]
  rfl

@[simp] theorem qsiEBWitness_zero (mu a b c : ℝ) : qsiEBWitness mu a b c 0 = 4 := by
  norm_num [qsiEBWitness]

theorem qsiEBWitness_continuous {mu : ℝ} (hmu : mu ≠ 0) (a b c : ℝ) :
    Continuous (qsiEBWitness mu a b c) := by
  have hx := qsiXMatrix_continuous mu
  have hy : Continuous (fun N => qsiNoise mu N (qsiDiffusionMatrix a b c)) := by
    simp only [qsiNoise_stationary_formula hmu]
    exact continuous_const.sub ((hx.mul continuous_const).mul hx.matrix_transpose)
  unfold qsiEBWitness
  fun_prop

theorem qsiEBWitness_tendsto {mu : ℝ} (hmu : 0 < mu) (hl : mu < 3/2) (a b c : ℝ) :
    Tendsto (qsiEBWitness mu a b c) atTop
      (𝓝 (1 - 4 * Matrix.det (qsiStationaryCovariance mu a b c))) := by
  unfold qsiEBWitness
  have hc : Continuous (fun A : Mat2 => Matrix.det A) := by
    simp only [Matrix.det_fin_two]
    fun_prop
  have hd := (hc.tendsto _).comp (qsiNoise_tendsto_stationary hmu hl a b c)
  have ht : Tendsto (fun N : ℝ => (-3 : ℝ)*N) atTop atBot :=
    Filter.Tendsto.const_mul_atTop_of_neg (by norm_num) tendsto_id
  have he : Tendsto (fun N : ℝ => Real.exp (-3*N)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ht
  have h1 : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hh := ((h1.add he).pow 2).sub (hd.const_mul 4)
  simpa only [qsiEBWitness, Function.comp_def, add_zero, one_pow] using hh

/-- A strict stationary determinant margin gives eventual Gaussian EB.
This is a matrix criterion, not a theorem about normal channels on Fock space. -/
theorem qsi_eventually_gaussianEB {mu a b c : ℝ} (hmu : 0 < mu) (hl : mu < 3/2)
    (hCP : (qsiInfinitesimalCP (qsiDiffusionMatrix a b c)).PosSemidef) :
    ∀ᶠ N in atTop, (qsiPatchGaussianData mu N (qsiDiffusionMatrix a b c)
      (qsiDiffusionMatrix_isSymm a b c)).GaussianEBScalar := by
  have hneg : 1 - 4 * Matrix.det (qsiStationaryCovariance mu a b c) < 0 := by
    nlinarith [qsi_stationary_det_strict hmu hl hCP]
  have ht := (qsiEBWitness_tendsto hmu hl a b c).eventually (gt_mem_nhds hneg)
  filter_upwards [ht, eventually_ge_atTop (0 : ℝ)] with N hn hN
  have hc := qsiPatchGaussianData_cp mu N (qsiDiffusionMatrix a b c)
    (qsiDiffusionMatrix_isSymm a b c) hN hCP
  apply (physical_gaussianEB_iff_witness_nonpos
    (⟨qsiPatchGaussianData mu N (qsiDiffusionMatrix a b c)
      (qsiDiffusionMatrix_isSymm a b c)⟩ : GaussianChannel1) hc).mpr
  rw [qsiEBWitness_eq]
  exact hn.le

/-- The actual threshold has a finite positive crossing. This theorem does
not claim that the crossing is unique or identify a numerical crossing time. -/
theorem qsi_gaussian_threshold_crossing {mu a b c : ℝ} (hmu : 0 < mu) (hl : mu < 3/2)
    (hCP : (qsiInfinitesimalCP (qsiDiffusionMatrix a b c)).PosSemidef) :
    ∃ N > 0, qsiEBWitness mu a b c N = 0 := by
  have hneg : 1 - 4 * Matrix.det (qsiStationaryCovariance mu a b c) < 0 := by
    nlinarith [qsi_stationary_det_strict hmu hl hCP]
  have ht := (qsiEBWitness_tendsto hmu hl a b c).eventually (gt_mem_nhds hneg)
  obtain ⟨T, hT, hn⟩ := ((eventually_gt_atTop (0 : ℝ)).and ht).exists
  have hzero : 0 ∈ Icc (qsiEBWitness mu a b c T) (qsiEBWitness mu a b c 0) := by
    constructor
    · exact hn.le
    · rw [qsiEBWitness_zero]; norm_num
  obtain ⟨N, hN, hz⟩ := intermediate_value_Icc' hT.le
    (qsiEBWitness_continuous hmu.ne' a b c).continuousOn hzero
  refine ⟨N, ?_, hz⟩
  have hne : N ≠ 0 := by
    intro heq
    rw [heq, qsiEBWitness_zero] at hz
    norm_num at hz
  exact lt_of_le_of_ne hN.1 (Ne.symm hne)

end Mukanov

/-! ## ReviewV14Spec -/

namespace Mukanov.PaperSpecV14
open Filter Topology Set
open scoped Matrix.Norms.L2Operator ComplexOrder

/-- Actual physical-mass MS boundary existence at every positive final scale. -/
def RawMSBoundaryExistence : Prop :=
  ∀ (r massRatio xStar ell : ℝ), r ≠ 0 → 0 < ell → ell ≤ xStar →
  ∀ x > 0, ∃ c > 0, c < x ∧ ∃ N : ℝ → PositiveModes,
    RawPositiveFrequencyBoundary r (massRatio^2 + r^2) xStar ell c N ∧
    ∀ u > c, (covariance4Uncertainty (modeCovariance (N u))).PosSemidef

theorem rawMSBoundaryExistence_checked : RawMSBoundaryExistence := by
  intro r massRatio xStar ell hr he hs x hx
  obtain ⟨c,W,N,hc,hcx,_hca,_hd,hsy,_ht,hn,hcov⟩ :=
    ms_raw_boundary_exists (m2 := massRatio^2 + r^2) hr he hs x hx
  refine ⟨c,hc,hcx,N,hn,?_⟩
  intro u hu
  rw [hcov u]
  exact symplecticVacuum_uncertainty (hsy u hu)

/-- Two raw modes are specified independently, without a prescribed tail solution. -/
def RawMSBoundaryUniqueness : Prop :=
  ∀ (r m2 xStar ell : ℝ), r ≠ 0 → 0 < ell → ell ≤ xStar →
  ∀ (c e : ℝ), 0 < c → 0 < e → ∀ N M : ℝ → PositiveModes,
    RawPositiveFrequencyBoundary r m2 xStar ell c N →
    RawPositiveFrequencyBoundary r m2 xStar ell e M → ∀ x > max c e, N x = M x

theorem rawMSBoundaryUniqueness_checked : RawMSBoundaryUniqueness := by
  intro r m2 xStar ell hr he hs c e hc _he N M hn hm x hx
  have hcx : c < x := (le_max_left c e).trans_lt hx
  have hex : e < x := (le_max_right c e).trans_lt hx
  obtain ⟨z,W,_P,_hz,hzx,_hza,hd,hsy,ht,_hp,_hcov⟩ :=
    ms_raw_boundary_exists (m2 := m2) hr he hs x (hc.trans hcx)
  have hu := ms_raw_boundary_unique hr he hs hd hsy ht hn x (max_lt hzx hcx)
  have hv := ms_raw_boundary_unique hr he hs hd hsy ht hm x (max_lt hzx hex)
  exact hu.1.trans hv.1.symm

/-- The fixed positive final scale is not required to lie in the UV tail.
State convergence, raw BD data, quantitative invariants and CP share one W. -/
def ConcreteMSPositiveStateChannel : Prop :=
  ∀ (r massRatio xStar ell : ℝ), r ≠ 0 → 0 < ell → ell ≤ xStar →
  ∀ (Sigma : ℝ → Mat4) (eps : ℝ → ℝ),
    (∀ t ≥ ell, ‖Sigma t - (1/2 : ℝ) • (1 : Mat4)‖ ≤ eps t) →
    Tendsto eps atTop (𝓝 0) → ∀ (VE : Mat2), VE.IsSymm → IsQuantumCovariance VE →
  ∀ x > 0, ∃ c : ℝ, ∃ W : ℝ → Mat4, ∃ N : ℝ → PositiveModes,
    0 < c ∧ c < x ∧
    (∀ u > c, HasDerivAt W (msGenerator u r (massRatio^2 + r^2) * W u) u) ∧
    (∀ u > c, IsPaperSymplectic (W u)) ∧
    RawPositiveFrequencyBoundary r (massRatio^2 + r^2) xStar ell c N ∧
    UVStateChannelConclusion (msPhysicalUVData r massRatio xStar ell)
      (constructedUVData W Sigma VE eps) x ∧
    Tendsto (fun t => fundamentalFlow W x t * Sigma t * (fundamentalFlow W x t).transpose)
      atTop (𝓝 (modeCovariance (N x))) ∧
    (∀ t > c, (msGaussianCPMatrix (systemBlock (fundamentalFlow W x t))
      (environmentBlock (fundamentalFlow W x t)) VE).PosSemidef)

theorem concreteMSPositiveStateChannel_checked : ConcreteMSPositiveStateChannel := by
  intro r massRatio xStar ell hr he hs Sigma eps hIn hEps VE hsVE hqVE x hx
  have hM := msCanonical_positiveFrequency (m2 := massRatio^2 + r^2) hr he hs
  obtain ⟨c,W,N,hc,hcx,_hca,hd,hsy,_ht,hn,hnt,_hcov,hu,hlim,hcp⟩ :=
    ms_positive_scale_independent_bd hr he hs Sigma eps hIn hEps VE hsVE hqVE hM x hx
  exact ⟨c,W,N,hc,hcx,hd,hsy,⟨hn,ms_raw_mode_dressed_limit hM.2 hnt⟩,hu,hlim,hcp⟩

/-- Actual QSI threshold existence and eventual matrix EB. Unique onset and
all-reference bosonic EB remain separate proof obligations. -/
def ActualQSIOnset : Prop := ∀ mu a b c : ℝ, 0 < mu → mu < 3/2 →
  (qsiInfinitesimalCP (qsiDiffusionMatrix a b c)).PosSemidef →
    (∃ N > 0, qsiEBWitness mu a b c N = 0) ∧
    (∀ᶠ N in atTop, (qsiPatchGaussianData mu N (qsiDiffusionMatrix a b c)
      (qsiDiffusionMatrix_isSymm a b c)).GaussianEBScalar)

theorem actualQSIOnset_checked : ActualQSIOnset := by
  intro mu a b c hmu hl hCP
  exact ⟨qsi_gaussian_threshold_crossing hmu hl hCP, qsi_eventually_gaussianEB hmu hl hCP⟩

end Mukanov.PaperSpecV14

/-! ## Unique QSI Gaussian threshold -/

namespace Mukanov
open Filter Topology Set
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

/-- Trace pairing of real PSD matrices, derived by a Gram factorization. -/
theorem real_psd_trace_mul_nonneg {A B : Mat2} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ Matrix.trace (A * B) := by
  obtain ⟨C,hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  have hp := (hA.mul_mul_conjTranspose_same C).trace_nonneg
  rw [← Matrix.trace_mul_cycle A C.conjTranspose C, Matrix.mul_assoc] at hp
  simpa only [hC, Matrix.star_eq_conjTranspose] using hp

/-- Determinant is monotone under addition of a PSD two-dimensional covariance. -/
theorem real_fin2_det_add_mono {A B : Mat2} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    Matrix.det A ≤ Matrix.det (A+B) := by
  have hAdj : (Mat2.omega * B * Mat2.omega.transpose).PosSemidef := by
    simpa only [Mat2.transpose, real_conjTranspose_matrix] using hB.mul_mul_conjTranspose_same Mat2.omega
  have hp := real_psd_trace_mul_nonneg hA hAdj
  have hs := (Matrix.isHermitian_iff_isSymm.mp hB.isHermitian).apply 0 1
  have hid : Matrix.det (A+B) - Matrix.det A = Matrix.det B +
      Matrix.trace (A * (Mat2.omega * B * Mat2.omega.transpose)) := by
    simp [Matrix.det_fin_two, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two,
      Mat2.transpose, Matrix.transpose_apply, Matrix.vecMul, dotProduct, Mat2.omega, hs]
    ring
  linarith [hB.det_nonneg]

/-- Monotone determinant of the actual QSI noise on nonnegative time. -/
theorem qsiNoise_det_monotone {mu a b c : ℝ}
    (hCP : (qsiInfinitesimalCP (qsiDiffusionMatrix a b c)).PosSemidef) :
    MonotoneOn (fun N => Matrix.det (qsiNoise mu N (qsiDiffusionMatrix a b c))) (Ici 0) := by
  have hy : ∀ t ≥ 0, (qsiNoise mu t (qsiDiffusionMatrix a b c)).PosSemidef := by
    intro t ht
    exact GaussianChannel1.physical_implies_noisePSD
      (⟨qsiPatchGaussianData mu t (qsiDiffusionMatrix a b c)
        (qsiDiffusionMatrix_isSymm a b c)⟩ : GaussianChannel1)
      (qsiPatchGaussianData_cp mu t (qsiDiffusionMatrix a b c)
        (qsiDiffusionMatrix_isSymm a b c) ht hCP)
  intro s hs t _ht hst
  have hz : (qsiXMatrix mu s * qsiNoise mu (t-s) (qsiDiffusionMatrix a b c) *
      (qsiXMatrix mu s).transpose).PosSemidef := by
    simpa only [Mat2.transpose, real_conjTranspose_matrix] using
      (hy (t-s) (sub_nonneg.mpr hst)).mul_mul_conjTranspose_same (qsiXMatrix mu s)
  have heq := qsiNoise_semigroup mu (t-s) s (qsiDiffusionMatrix a b c)
  rw [sub_add_cancel] at heq
  change Matrix.det (qsiNoise mu s (qsiDiffusionMatrix a b c)) ≤
    Matrix.det (qsiNoise mu t (qsiDiffusionMatrix a b c))
  rw [heq]
  exact real_fin2_det_add_mono (hy s hs) hz

/-- The actual Gaussian threshold witness is strictly decreasing, not merely
nonpositive on a grid or at the final time. -/
theorem qsiEBWitness_strictAntiOn {mu a b c : ℝ}
    (hCP : (qsiInfinitesimalCP (qsiDiffusionMatrix a b c)).PosSemidef) :
    StrictAntiOn (qsiEBWitness mu a b c) (Ici 0) := by
  intro s hs t ht hst
  have hd := qsiNoise_det_monotone (mu := mu) hCP hs ht hst.le
  have he : Real.exp (-3*t) < Real.exp (-3*s) := Real.exp_lt_exp.mpr (by linarith)
  have hp : 0 < (Real.exp (-3*s) - Real.exp (-3*t)) *
      (2 + Real.exp (-3*s) + Real.exp (-3*t)) :=
    mul_pos (sub_pos.mpr he) (by positivity)
  dsimp [qsiEBWitness]
  nlinarith

/-- Finite existence and unique onset for the actual QSI Gaussian criterion. -/
theorem qsi_gaussian_threshold_unique {mu a b c : ℝ} (hmu : 0 < mu) (hl : mu < 3/2)
    (hCP : (qsiInfinitesimalCP (qsiDiffusionMatrix a b c)).PosSemidef) :
    ∃! N : ℝ, 0 < N ∧ qsiEBWitness mu a b c N = 0 := by
  obtain ⟨N,hN,hz⟩ := qsi_gaussian_threshold_crossing hmu hl hCP
  refine ⟨N,⟨hN,hz⟩,?_⟩
  intro t ht
  exact (qsiEBWitness_strictAntiOn (mu := mu) hCP).injOn ht.1.le hN.le (ht.2.trans hz.symm)

end Mukanov

namespace Mukanov.PaperSpecV14
open Filter Topology Set
open scoped Matrix.Norms.L2Operator ComplexOrder

def ActualQSIUniqueOnset : Prop := ∀ mu a b c : ℝ, 0 < mu → mu < 3/2 →
  (qsiInfinitesimalCP (qsiDiffusionMatrix a b c)).PosSemidef →
    ∃! N : ℝ, 0 < N ∧ qsiEBWitness mu a b c N = 0

theorem actualQSIUniqueOnset_checked : ActualQSIUniqueOnset := by
  intro mu a b c hmu hl hCP
  exact qsi_gaussian_threshold_unique hmu hl hCP

end Mukanov.PaperSpecV14

/-! ## Exact Gaussian EB time set -/

namespace Mukanov
open Set
open scoped Matrix.Norms.L2Operator ComplexOrder

/-- The Gaussian threshold holds exactly at and after the unique crossing. -/
theorem qsi_gaussianEB_iff_after_zero {mu a b c T N : ℝ}
    (hCP : (qsiInfinitesimalCP (qsiDiffusionMatrix a b c)).PosSemidef)
    (hT : 0 < T) (hz : qsiEBWitness mu a b c T = 0) (hN : 0 ≤ N) :
    (qsiPatchGaussianData mu N (qsiDiffusionMatrix a b c)
      (qsiDiffusionMatrix_isSymm a b c)).GaussianEBScalar ↔ T ≤ N := by
  have hc := qsiPatchGaussianData_cp mu N (qsiDiffusionMatrix a b c)
    (qsiDiffusionMatrix_isSymm a b c) hN hCP
  rw [physical_gaussianEB_iff_witness_nonpos
    (⟨qsiPatchGaussianData mu N (qsiDiffusionMatrix a b c)
      (qsiDiffusionMatrix_isSymm a b c)⟩ : GaussianChannel1) hc, qsiEBWitness_eq]
  constructor
  · intro h
    by_contra hn
    have hv := qsiEBWitness_strictAntiOn (mu := mu) hCP hN hT.le (lt_of_not_ge hn)
    rw [hz] at hv
    exact (not_lt_of_ge h) hv
  · intro h
    rcases lt_or_eq_of_le h with hlt | heq
    · have hv := qsiEBWitness_strictAntiOn (mu := mu) hCP hT.le hN hlt
      rw [hz] at hv
      exact hv.le
    · rw [← heq, hz]

/-- Exact interval of Gaussian EB times and its infimum for actual QSI data. -/
theorem qsi_gaussianEB_times {mu a b c : ℝ} (hmu : 0 < mu) (hl : mu < 3/2)
    (hCP : (qsiInfinitesimalCP (qsiDiffusionMatrix a b c)).PosSemidef) :
    ∃ T > 0,
      {N : ℝ | 0 ≤ N ∧ (qsiPatchGaussianData mu N (qsiDiffusionMatrix a b c)
        (qsiDiffusionMatrix_isSymm a b c)).GaussianEBScalar} = Ici T ∧
      sInf {N : ℝ | 0 ≤ N ∧ (qsiPatchGaussianData mu N (qsiDiffusionMatrix a b c)
        (qsiDiffusionMatrix_isSymm a b c)).GaussianEBScalar} = T := by
  obtain ⟨T,hT,hz⟩ := qsi_gaussian_threshold_crossing hmu hl hCP
  have heq : {N : ℝ | 0 ≤ N ∧ (qsiPatchGaussianData mu N (qsiDiffusionMatrix a b c)
      (qsiDiffusionMatrix_isSymm a b c)).GaussianEBScalar} = Ici T := by
    ext N
    constructor
    · rintro ⟨hN,hEB⟩
      exact (qsi_gaussianEB_iff_after_zero hCP hT hz hN).mp hEB
    · intro hTN
      have hN : 0 ≤ N := hT.le.trans hTN
      exact ⟨hN,(qsi_gaussianEB_iff_after_zero hCP hT hz hN).mpr hTN⟩
  refine ⟨T,hT,heq,?_⟩
  rw [heq, csInf_Ici]

end Mukanov

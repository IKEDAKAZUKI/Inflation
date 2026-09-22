import Mukanov.Paper.GlobalCompletion
import Mukanov.MS.BDTail


namespace Mukanov
open MeasureTheory Set Filter Topology Asymptotics
open scoped Matrix.Norms.L2Operator ComplexOrder

/-- The environment is the actual entropy marginal at each preparation
surface, not a fixed vacuum and not a freely chosen constant covariance. -/
noncomputable def retainedBDEnvironment (W : ℝ → Mat4) (t : ℝ) : Mat2 :=
  block22 (symplecticVacuumCovariance (W t))
noncomputable def retainedBDNu (W : ℝ → Mat4) (t : ℝ) : ℝ :=
  Real.sqrt (Matrix.det (retainedBDEnvironment W t))
noncomputable def retainedFlowNoise (W : ℝ → Mat4) (x t : ℝ) : Mat2 :=
  flowNoise W (retainedBDEnvironment W t) x t
noncomputable def retainedFlowY (W : ℝ → Mat4) (x t : ℝ) : ℝ :=
  Real.sqrt (Matrix.det (retainedFlowNoise W x t))
noncomputable def retainedEnvironmentPeriodError (W : ℝ → Mat4) (r t : ℝ) : ℝ :=
  |retainedBDNu W (periodShift r t)-retainedBDNu W t|

lemma block22_opNorm_le (A : Mat4) : ‖block22 A‖ ≤ ‖A‖ := by
  have he : block22 A=selectMode 1*A*(selectMode 1).transpose := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [block22,selectMode,Matrix.mul_apply,Matrix.transpose_apply,
        Fintype.sum_prod_type,Fin.sum_univ_two]
  rw [he]
  calc
    _ ≤ ‖selectMode 1*A‖*‖(selectMode 1).transpose‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖selectMode 1‖*‖A‖)*‖(selectMode 1).transpose‖ :=
      mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ = ‖A‖ := by rw [real_opNorm_transpose,selectMode_opNorm]; ring

lemma block22_vacuum_error (V : Mat4) :
    ‖block22 V-vacuumCovariance‖ ≤ ‖V-(1/2:ℝ) • (1:Mat4)‖ := by
  have he : block22 (V-(1/2:ℝ) • (1:Mat4))=block22 V-vacuumCovariance := by
    ext i j
    simp [block22,vacuumCovariance,Matrix.one_apply]
  rw [← he]
  exact block22_opNorm_le _

lemma retainedBDEnvironment_posSemidef (W : ℝ → Mat4) (t : ℝ) :
    (retainedBDEnvironment W t).PosSemidef := by
  have hp : (symplecticVacuumCovariance (W t)).PosSemidef := by
    simpa only [symplecticVacuumCovariance,Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.posSemidef_self_mul_conjTranspose (W t)).smul (by norm_num : (0:ℝ) ≤ 1/2)
  exact hp.submatrix (fun i : Quad => ((1:Mode),i))

/-- Actual retained entropy covariance and the resulting matrix-CP map at
all positive preparation scales; no assumption of a pure entropy marginal. -/
theorem retainedBDEnvironment_physical {W : ℝ → Mat4}
    (hW : ∀ t>0,IsPaperSymplectic (W t)) {x t : ℝ} (hx : 0<x) (ht : 0<t) :
    IsQuantumCovariance (retainedBDEnvironment W t) ∧
      (msGaussianCPMatrix (systemBlock (fundamentalFlow W x t))
        (environmentBlock (fundamentalFlow W x t)) (retainedBDEnvironment W t)).PosSemidef := by
  have he := quantum_covariance_entropy_marginal (symplecticVacuum_uncertainty (hW t ht))
  exact ⟨he,ms_gaussian_cp_of_paperSymplectic
    (paperSymplectic_mul (hW x hx) (paperSymplectic_inverse (hW t ht))) he⟩

lemma sqrt_deviation_from_half {d : ℝ} (hd : 0 ≤ d) :
    |Real.sqrt d-1/2| ≤ 2*|d-1/4| := by
  have hs := Real.sq_sqrt hd
  have hn := Real.sqrt_nonneg d
  have he : (Real.sqrt d-1/2)*(Real.sqrt d+1/2)=d-1/4 := by nlinarith only [hs]
  have ha := congrArg abs he
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ Real.sqrt d+1/2)] at ha
  nlinarith [abs_nonneg (Real.sqrt d-1/2)]

lemma environment_nu_vacuum_error {V : Mat2} (hV : V.PosSemidef)
    (he : ‖V-vacuumCovariance‖ ≤ 1) :
    |Real.sqrt (Matrix.det V)-1/2| ≤ 4*‖V-vacuumCovariance‖ := by
  have hvnorm : ‖vacuumCovariance‖=(1/2:ℝ) := by
    simp [vacuumCovariance,norm_smul]
  have hvdet : Matrix.det vacuumCovariance=(1/4:ℝ) := by
    norm_num [vacuumCovariance,Matrix.det_fin_two]
  have hn : ‖V‖ ≤ ‖V-vacuumCovariance‖+1/2 := by
    simpa only [sub_add_cancel,hvnorm] using norm_add_le (V-vacuumCovariance) vacuumCovariance
  have hd := det2_difference_opNorm V vacuumCovariance
  rw [hvnorm,hvdet] at hd
  have hs := sqrt_deviation_from_half hV.det_nonneg
  nlinarith [norm_nonneg (V-vacuumCovariance)]

lemma periodShift_tendsto_atTop (r : ℝ) : Tendsto (periodShift r) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (b/Real.exp (logPreparationPeriod r))] with t ht
  exact (div_le_iff₀ (Real.exp_pos _)).mp ht

/-- The canonical BD ultraviolet tail is inherited by the actual entropy
symplectic eigenvalue on the SAME global propagator. -/
theorem ms_retained_nu_isBigO {r m2 xStar ell : ℝ}
    (hr : r ≠ 0) (he : 0<ell) (hs : ell ≤ xStar) {W : ℝ → Mat4}
    (ht : ∀ t>msTailCutoff r ell,W t=msCanonicalW (m2 := m2) hr he hs t) :
    (fun t => retainedBDNu W t-1/2) =O[atTop] (fun t : ℝ => t⁻¹) := by
  have hb : (fun t => symplecticVacuumCovariance (W t)-(1/2:ℝ) • (1:Mat4)) =O[atTop]
      (fun t : ℝ => t⁻¹) := by
    apply (ms_bd_covariance_isBigO (m2 := m2) hr he hs).congr' _ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop (msTailCutoff r ell)] with t ht0
    rw [ht t ht0]
  obtain ⟨C,hC,hbound⟩ := hb.exists_nonneg
  have hlim := (hb.trans_tendsto tendsto_inv_atTop_zero).norm
  simp only [norm_zero] at hlim
  apply IsBigO.of_bound (4*C)
  filter_upwards [hbound.bound,hlim.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with t hB hsmall
  have hp := block22_vacuum_error (symplecticVacuumCovariance (W t))
  have hsmall' : ‖retainedBDEnvironment W t-vacuumCovariance‖ ≤ 1 := hp.trans hsmall.le
  have hnu := environment_nu_vacuum_error (retainedBDEnvironment_posSemidef W t) hsmall'
  rw [Real.norm_eq_abs]
  calc
    _ ≤ 4*‖retainedBDEnvironment W t-vacuumCovariance‖ := hnu
    _ ≤ 4*‖symplecticVacuumCovariance (W t)-(1/2:ℝ) • (1:Mat4)‖ := mul_le_mul_of_nonneg_left hp (by norm_num)
    _ ≤ 4*(C*‖t⁻¹‖) := mul_le_mul_of_nonneg_left hB (by norm_num)
    _ = _ := by ring

/-- This is the manuscript's varying-environment epsilon_E, derived from
the actual BD tail rather than assumed or set to zero. -/
theorem ms_retained_environment_period_isBigO {r m2 xStar ell : ℝ}
    (hr : r ≠ 0) (he : 0<ell) (hs : ell ≤ xStar) {W : ℝ → Mat4}
    (ht : ∀ t>msTailCutoff r ell,W t=msCanonicalW (m2 := m2) hr he hs t) :
    retainedEnvironmentPeriodError W r =O[atTop] (fun t : ℝ => t⁻¹) := by
  obtain ⟨C,hC,hbound⟩ := (ms_retained_nu_isBigO hr he hs ht).exists_nonneg
  apply IsBigO.of_bound (2*C)
  filter_upwards [hbound.bound,(periodShift_tendsto_atTop r).eventually hbound.bound,
    eventually_gt_atTop (0:ℝ)] with t ht1 ht2 hpos
  have hst := periodShift_ge hr hpos.le
  have hspos := hpos.trans_le hst
  have hi : (periodShift r t)⁻¹ ≤ t⁻¹ := inv_anti₀ hpos hst
  simp only [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hpos)] at ht1
  simp only [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hspos)] at ht2
  have htri : |retainedBDNu W (periodShift r t)-retainedBDNu W t| ≤
      |retainedBDNu W (periodShift r t)-1/2|+|retainedBDNu W t-1/2| := by
    have h := abs_sub_le (retainedBDNu W (periodShift r t)) (1/2:ℝ) (retainedBDNu W t)
    simpa only [abs_sub_comm (1/2:ℝ)] using h
  have hmul := mul_le_mul_of_nonneg_left hi hC
  simp only [retainedEnvironmentPeriodError,Real.norm_eq_abs,abs_abs,abs_of_pos (inv_pos.mpr hpos)]
  nlinarith only [htri,ht1,ht2,hmul]

lemma varying_environment_amplitude_bound {nu eta a b Q M : ℝ}
    (he : 0 ≤ eta) (heQ : eta ≤ Q) (ha : |a| ≤ M) :
    abs (eta*|1-b|-nu*|1-a|) ≤ Q*|b-a|+(1+M)*|eta-nu| := by
  have hd : eta*|1-b|-nu*|1-a|=(eta*|1-b|-eta*|1-a|)+(eta-nu)*|1-a| := by ring
  have h1 := one_environment_noise_amplitude_lipschitz (a := a) (b := b) he
  have h2 : |1-a| ≤ 1+M := by
    have h := abs_sub 1 a
    norm_num only [abs_one] at h
    linarith
  rw [hd]
  calc
    _ ≤ abs (eta*|1-b|-eta*|1-a|)+abs ((eta-nu)*|1-a|) := abs_add_le _ _
    _ ≤ eta*|b-a|+|eta-nu| *|1-a| := by
      rw [abs_mul,abs_abs]
      exact add_le_add h1 le_rfl
    _ ≤ Q*|b-a|+|eta-nu| *(1+M) :=
      add_le_add (mul_le_mul_of_nonneg_right heQ (abs_nonneg _))
        (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
    _ = _ := by ring

/-- The same symplectic flow with two DIFFERENT preparation-dependent
marginals. The extra environmental variation is present explicitly. -/
theorem retainedFlowY_period_bound {W : ℝ → Mat4} {r x t Q M : ℝ}
    (hx : IsPaperSymplectic (W x)) (ht : IsPaperSymplectic (W t))
    (hst : IsPaperSymplectic (W (periodShift r t)))
    (hnu : retainedBDNu W (periodShift r t) ≤ Q) (hresp : |flowResponse W x t| ≤ M) :
    |retainedFlowY W x (periodShift r t)-retainedFlowY W x t| ≤
      Q*|flowResponse W x (periodShift r t)-flowResponse W x t|+
        (1+M)*retainedEnvironmentPeriodError W r t := by
  have hp (u : ℝ) (hu : IsPaperSymplectic (W u)) :
      retainedFlowY W x u=retainedBDNu W u*|1-flowResponse W x u| :=
    msChannelNoise_y_identity (paperSymplectic_topLeft (paperSymplectic_mul hx (paperSymplectic_inverse hu)))
  rw [hp t ht,hp (periodShift r t) hst]
  exact varying_environment_amplitude_bound (Real.sqrt_nonneg _) hnu hresp

end Mukanov

namespace Mukanov
open MeasureTheory Set Filter Topology Asymptotics
open scoped Matrix.Norms.L2Operator ComplexOrder

/-- Actual response bounds of the same global MS propagator. The auxiliary
zero-noise specialization here extracts a response-only theorem; the retained
environment used below is not replaced by this auxiliary covariance. -/
theorem ms_global_response_period_bounds {r m2 xStar ell : ℝ}
    (hr : r ≠ 0) (he : 0<ell) (hs : ell ≤ xStar) {W : ℝ → Mat4}
    (hW : ∀ t>0,IsPaperSymplectic (W t))
    (ht : ∀ t>msTailCutoff r ell,W t=msCanonicalW (m2 := m2) hr he hs t)
    {x : ℝ} (hx : 0<x) :
    ∃ C M : ℝ, 0 ≤ C ∧ 0 ≤ M ∧ ∀ᶠ t in atTop,
      |flowResponse W x t| ≤ M ∧
      |flowResponse W x (periodShift r t)-flowResponse W x t| ≤
        C*(msUVData r m2 xStar ell).epsUV t := by
  let d := msUVData r m2 xStar ell
  let F := msCanonicalF (m2 := m2) hr he hs
  let C0 := uvLinearConstant (msMultiplierConstant r m2 ell)
  have hUV := msUV_hypotheses (m2 := m2) hr he hs
  have hC0 : 1 ≤ C0 := by
    dsimp [C0,uvLinearConstant]
    have hck := hUV.cK_nonneg
    apply le_add_of_nonneg_right
    positivity
  have hF := msCanonicalF_spec (m2 := m2) hr he hs
  obtain ⟨b,hba,hb⟩ := hF.2.2.2
  have htail : ∀ t>msTailCutoff r ell,W t=restoredFundamental d.rawFrame F t := ht
  have hper := raw_channel_periodic_of_tail d hUV hC0
    ⟨b,hba,fun t ht0 => (hb t ht0).2⟩ htail hW (0:Mat2) (by rw [Matrix.posSemidef_iff_dotProduct_mulVec]; constructor <;> simp) x hx
  have hsmall : ∀ᶠ t in atTop,‖(F t)⁻¹-1‖ ≤ 1 := by
    have hlim : Tendsto (fun t => C0*(d.epsOsc t+d.epsRem t)) atTop (𝓝 (0:ℝ)) := by
      simpa using (hUV.epsOsc_tends.add hUV.epsRem_tends).const_mul C0
    filter_upwards [eventually_ge_atTop b,hlim.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))]
      with t htb ht0
    exact ((hb t htb).2).trans ht0.le
  refine ⟨8*C0*‖W x‖^2,4*‖W x‖^2,by positivity,by positivity,?_⟩
  filter_upwards [hper,hsmall,eventually_gt_atTop (msTailCutoff r ell)] with t hp hi hta
  constructor
  · have hQ := preparationReducedFlow_norm d W F x t hi
    have hdet := abs_det_le_opNorm_sq (systemBlock (preparationReducedFlow d W F x t))
    have hn := (systemBlock_opNorm_le (preparationReducedFlow d W F x t)).trans hQ
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hn 2
    change |Matrix.det (systemBlock (fundamentalFlow W x t))| ≤ _
    rw [← preparationReducedFlow_systemDet d W F x t (htail t hta)]
    nlinarith only [hdet,hsq]
  · have hzero : ∀ u,Matrix.det (flowNoise W (0:Mat2) x u)=0 := by
      intro u
      simp [flowNoise,msChannelNoise,Matrix.det_zero]
    have hp' := hp.1
    simp only [hzero,sub_self,abs_zero,add_zero,Matrix.det_zero,mul_zero,zero_mul,
      add_zero,mul_one] at hp'
    exact hp'

/-- Complete varying-environment inequality in the paper, with a uniform
constant in preparation scale and the actual entropy-marginal variation term. -/
theorem ms_retained_environment_periodicity {r m2 xStar ell : ℝ}
    (hr : r ≠ 0) (he : 0<ell) (hs : ell ≤ xStar) {W : ℝ → Mat4}
    (hW : ∀ t>0,IsPaperSymplectic (W t))
    (ht : ∀ t>msTailCutoff r ell,W t=msCanonicalW (m2 := m2) hr he hs t)
    {x : ℝ} (hx : 0<x) :
    retainedEnvironmentPeriodError W r =O[atTop] (fun t : ℝ => t⁻¹) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in atTop,
      |flowResponse W x (periodShift r t)-flowResponse W x t|+
      |retainedFlowY W x (periodShift r t)-retainedFlowY W x t| ≤
        C*((msUVData r m2 xStar ell).epsUV t+retainedEnvironmentPeriodError W r t) := by
  have hnu := ms_retained_nu_isBigO hr he hs ht
  have hlim : Tendsto (retainedBDNu W) atTop (𝓝 (1/2:ℝ)) := by
    have h := (hnu.trans_tendsto tendsto_inv_atTop_zero).add_const (1/2:ℝ)
    simpa only [sub_add_cancel,zero_add] using h
  have hnub : ∀ᶠ t in atTop,retainedBDNu W (periodShift r t) ≤ 2 := by
    filter_upwards [((hlim.comp (periodShift_tendsto_atTop r)).eventually
      (gt_mem_nhds (by norm_num : (1/2:ℝ)<2)))] with t ht0
    exact ht0.le
  obtain ⟨C,M,hC,hM,hresponse⟩ := ms_global_response_period_bounds hr he hs hW ht hx
  refine ⟨ms_retained_environment_period_isBigO hr he hs ht,3*C+1+M,by positivity,?_⟩
  filter_upwards [hresponse,hnub,eventually_gt_atTop (0:ℝ),eventually_ge_atTop ell]
    with t hR hnu2 ht0 hte
  have hs0 := ht0.trans_le (periodShift_ge hr ht0.le)
  have hy := retainedFlowY_period_bound (r := r) (hW x hx) (hW t ht0) (hW _ hs0) hnu2 hR.1
  have heps : 0 ≤ (msUVData r m2 xStar ell).epsUV t := by
    exact add_nonneg (add_nonneg ((msUV_hypotheses hr he hs).epsOsc_nonneg t hte)
      ((msUV_hypotheses hr he hs).epsRem_nonneg t hte))
      ((msUV_hypotheses hr he hs).epsTurn_nonneg t hte)
  have henv : 0 ≤ retainedEnvironmentPeriodError W r t := abs_nonneg _
  have h1 := mul_nonneg (show (0:ℝ) ≤ 1+M by positivity) heps
  have h2 := mul_nonneg (show (0:ℝ) ≤ 3*C by positivity) henv
  nlinarith only [hy,hR.2,h1,h2]

/-- Both actual retained-channel invariants are asymptotically periodic.
The square-root noise may vanish; no artificial regular-stratum premise. -/
theorem ms_retained_periodic_tendsto {r m2 xStar ell : ℝ}
    (hr : r ≠ 0) (he : 0<ell) (hs : ell ≤ xStar) {W : ℝ → Mat4}
    (hW : ∀ t>0,IsPaperSymplectic (W t))
    (ht : ∀ t>msTailCutoff r ell,W t=msCanonicalW (m2 := m2) hr he hs t)
    {x : ℝ} (hx : 0<x) :
    Tendsto (fun t => |flowResponse W x (periodShift r t)-flowResponse W x t|+
      |retainedFlowY W x (periodShift r t)-retainedFlowY W x t|) atTop (𝓝 (0:ℝ)) := by
  obtain ⟨hE,C,hC,hb⟩ := ms_retained_environment_periodicity hr he hs hW ht hx
  have hlim := ((uvError_tends_zero (msUV_hypotheses (m2 := m2) hr he hs)).add
    (hE.trans_tendsto tendsto_inv_atTop_zero)).const_mul C
  apply squeeze_zero' (Eventually.of_forall (fun _ => add_nonneg (abs_nonneg _) (abs_nonneg _))) hb
  simpa only [add_zero,mul_zero] using hlim

end Mukanov


namespace Mukanov
open MeasureTheory Set Filter Topology Asymptotics
open scoped Matrix.Norms.L2Operator ComplexOrder

noncomputable def modeEnvironment (N : ℝ → PositiveModes) (t : ℝ) : Mat2 :=
  block22 (modeCovariance (N t))
noncomputable def modeEnvironmentNu (N : ℝ → PositiveModes) (t : ℝ) : ℝ :=
  Real.sqrt (Matrix.det (modeEnvironment N t))
noncomputable def modeEnvironmentPeriodError (N : ℝ → PositiveModes) (r t : ℝ) : ℝ :=
  |modeEnvironmentNu N (periodShift r t)-modeEnvironmentNu N t|
noncomputable def modeEnvironmentNoiseY (W : ℝ → Mat4) (N : ℝ → PositiveModes) (x t : ℝ) : ℝ :=
  Real.sqrt (Matrix.det (flowNoise W (modeEnvironment N t) x t))

/-- A single global MS fundamental matrix and the independently specified BD
modes, together with the actual preparation-varying entropy marginal and its
noise periodicity. The original physical mass coefficient is massRatio^2+r^2. -/
theorem ms_actual_retained_BD_periodicity {r massRatio xStar ell : ℝ}
    (hr : r ≠ 0) (he : 0<ell) (hs : ell ≤ xStar) :
    ∃ W : ℝ → Mat4,∃ N : ℝ → PositiveModes,
      RawPositiveFrequencyBoundary r (massRatio^2+r^2) xStar ell 0 N ∧
      (∀ x>0,HasDerivAt W (msGenerator x r (massRatio^2+r^2)*W x) x) ∧
      (∀ M : ℝ → PositiveModes,
        RawPositiveFrequencyBoundary r (massRatio^2+r^2) xStar ell 0 M →
        ∀ x>0,M x=N x) ∧
      (∀ x>0,∀ t>0,
        IsQuantumCovariance (modeEnvironment N t) ∧
        (msGaussianCPMatrix (systemBlock (fundamentalFlow W x t))
          (environmentBlock (fundamentalFlow W x t)) (modeEnvironment N t)).PosSemidef) ∧
      modeEnvironmentPeriodError N r =O[atTop] (fun t : ℝ => t⁻¹) ∧
      (∀ x>0,∃ C : ℝ,0 ≤ C ∧ ∀ᶠ t in atTop,
        |flowResponse W x (periodShift r t)-flowResponse W x t|+
        |modeEnvironmentNoiseY W N x (periodShift r t)-modeEnvironmentNoiseY W N x t| ≤
          C*((msPhysicalUVData r massRatio xStar ell).epsUV t+modeEnvironmentPeriodError N r t)) ∧
      (∀ x>0,Tendsto (fun t => |flowResponse W x (periodShift r t)-flowResponse W x t|+
        |modeEnvironmentNoiseY W N x (periodShift r t)-modeEnvironmentNoiseY W N x t|)
        atTop (𝓝 (0:ℝ))) := by
  obtain ⟨W,N,hd,hsy,ht,hn,hcov,hphys,htrans,hcp⟩ :=
    ms_global_boundary_exists (m2 := massRatio^2+r^2) hr he hs
  have hE (t : ℝ) : modeEnvironment N t=retainedBDEnvironment W t := by
    unfold modeEnvironment retainedBDEnvironment
    rw [hcov t]
  have hNu : modeEnvironmentNu N=retainedBDNu W := by
    funext t
    unfold modeEnvironmentNu retainedBDNu
    rw [hE]
  have hErr : modeEnvironmentPeriodError N r=retainedEnvironmentPeriodError W r := by
    funext t
    unfold modeEnvironmentPeriodError retainedEnvironmentPeriodError
    rw [hNu]
  have hY (x : ℝ) : modeEnvironmentNoiseY W N x=retainedFlowY W x := by
    funext t
    unfold modeEnvironmentNoiseY retainedFlowY retainedFlowNoise
    rw [hE]
  refine ⟨W,N,hn,hd,?_,?_,?_,?_,?_⟩
  · intro M hm x hx
    exact ms_global_raw_boundary_unique hr he hs hm hn x hx
  · intro x hx t ht0
    have hephys := quantum_covariance_entropy_marginal (hphys t ht0)
    exact ⟨hephys,hcp _ hephys x hx t ht0⟩
  · rw [hErr]
    exact ms_retained_environment_period_isBigO hr he hs ht
  · intro x hx
    rw [hY,hErr]
    exact (ms_retained_environment_periodicity hr he hs hsy ht hx).2
  · intro x hx
    rw [hY]
    exact ms_retained_periodic_tendsto hr he hs hsy ht hx

end Mukanov

import Inflation.Ultraviolet.InteractionFrame
import Inflation.Ultraviolet.CanonicalEstimates

namespace Inflation
open MeasureTheory Set Filter Topology
open scoped Matrix.Norms.L2Operator ComplexOrder

/-- The state estimate is assembled from a quantified estimate for the same F.
This helper does not assert that a separately supplied F was constructed. -/
theorem raw_state_bound_of_normalized_tail
    (d : UVKernelData) {F : ℝ → Mat4} {xMin cK a C0 : ℝ}
    (h : UVHypotheses d xMin cK) (hC0 : 0 ≤ C0)
    (hF : Tendsto F atTop (𝓝 (1:Mat4)))
    (hs : ∀ x ∈ Ioi a, IsPaperSymplectic (F x))
    (hb : ∃ b ≥ a, ∀ t ≥ b, ‖F t-1‖ ≤ C0*(d.epsOsc t+d.epsRem t))
    (Sigma : ℝ → Mat4) (eps : ℝ → ℝ)
    (hIn : ∀ t ≥ xMin, ‖Sigma t-(1/2:ℝ) • (1:Mat4)‖ ≤ eps t)
    (hEps : Tendsto eps atTop (𝓝 0)) (x : ℝ) :
    ∃ C b : ℝ, 0 ≤ C ∧ a < b ∧
      (∀ t ≥ b, ‖restoredFlow d.rawFrame F x t * Sigma t *
        (restoredFlow d.rawFrame F x t).transpose -
        symplecticVacuumCovariance (restoredFundamental d.rawFrame F x)‖ ≤
        C*(d.epsUV t+eps t)) ∧
      Tendsto (fun t => restoredFlow d.rawFrame F x t * Sigma t *
        (restoredFlow d.rawFrame F x t).transpose) atTop
        (𝓝 (symplecticVacuumCovariance (restoredFundamental d.rawFrame F x))) := by
  obtain ⟨b0, hb0, hbound⟩ := hb
  have ht : Tendsto (fun t => ‖F t-1‖) atTop (𝓝 (0:ℝ)) := by
    have hh : Tendsto (fun t => F t-(1:Mat4)) atTop (𝓝 (0:Mat4)) := by
      simpa using hF.sub (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1:Mat4)) atTop (𝓝 (1:Mat4)))
    simpa using hh.norm
  obtain ⟨b1,hb1⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)))
  let b := max (max b0 b1) (max xMin (a+1))
  let C := ‖restoredFundamental d.rawFrame F x‖^2*((3/2:ℝ)*C0+4)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hba : a < b := by
    have : a+1 ≤ b := (le_max_right xMin (a+1)).trans (le_max_right _ _)
    linarith
  have hfinal : ∀ t ≥ b, ‖restoredFlow d.rawFrame F x t * Sigma t *
      (restoredFlow d.rawFrame F x t).transpose -
      symplecticVacuumCovariance (restoredFundamental d.rawFrame F x)‖ ≤ C*(d.epsUV t+eps t) := by
    intro t ht
    have ht0 : b0 ≤ t := ((le_max_left b0 b1).trans (le_max_left _ _)).trans ht
    have ht1 : b1 ≤ t := ((le_max_right b0 b1).trans (le_max_left _ _)).trans ht
    have htmin : xMin ≤ t := ((le_max_left xMin (a+1)).trans (le_max_right _ _)).trans ht
    have hta : a < t := hba.trans_le ht
    have hUV : 0 ≤ d.epsUV t := add_nonneg
      (add_nonneg (h.epsOsc_nonneg t htmin) (h.epsRem_nonneg t htmin)) (h.epsTurn_nonneg t htmin)
    have hi : 0 ≤ eps t := (norm_nonneg _).trans (hIn t htmin)
    have hd : ‖F t-1‖ ≤ C0*d.epsUV t := by
      apply (hbound t ht0).trans
      apply mul_le_mul_of_nonneg_left _ hC0
      exact le_add_of_nonneg_right (h.epsTurn_nonneg t htmin)
    apply (restoredFlow_covariance_linear_bound d.rawFrame F x t (Sigma t)
      (uv_rawFrame_orthogonal d t) (hs t hta) (hb1 t ht1).le (hIn t htmin)).trans
    change _ ≤ (‖restoredFundamental d.rawFrame F x‖^2 * ((3/2:ℝ)*C0+4))*(d.epsUV t+eps t)
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    nlinarith [mul_nonneg hC0 hi]
  refine ⟨C,b,hC,hba,hfinal,?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have he : Tendsto (fun t => C*(d.epsUV t+eps t)) atTop (𝓝 (0:ℝ)) := by
    simpa using ((uvError_tends_zero h).add hEps).const_mul C
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ he
  filter_upwards [eventually_ge_atTop b] with t ht
  exact hfinal t ht

/-- Concrete canonical construction, raw-frame ODE and quantitative state
convergence. The limit is built in the original rescaled quadratures.
The scope is x>a; earlier-time continuation and the channel bound remain separate. -/
theorem uv_canonical_raw_state {d : UVKernelData} {xMin cK a : ℝ}
    (h : UVHypotheses d xMin cK) (ha : xMin ≤ a)
    (hsmall : ∀ x ∈ Ici a, ‖d.P x‖ ≤ (1/2:ℝ))
    (hr : AEStronglyMeasurable d.KremRot (volume.restrict (Ici a)))
    (hm : AEStronglyMeasurable
      (fun x => nearIdentityGenerator (d.P x) (d.KoscRot x) (d.KremRot x))
      (volume.restrict (Ici a)))
    (hco : ContinuousOn d.KoscRot (Ioi xMin))
    (hcL : ContinuousOn
      (fun x => nearIdentityGenerator (d.P x) (d.KoscRot x) (d.KremRot x)) (Ioi a))
    (hK : ∀ x ∈ Ioi a, (d.KoscRot x+d.KremRot x).transpose*omega4+
      omega4*(d.KoscRot x+d.KremRot x)=0)
    (hTheta : ContinuousOn (fun u => d.r u / u) (Ioi xMin))
    (Sigma : ℝ → Mat4) (eps : ℝ → ℝ)
    (hIn : ∀ t ≥ xMin, ‖Sigma t-(1/2:ℝ) • (1:Mat4)‖ ≤ eps t)
    (hEps : Tendsto eps atTop (𝓝 0)) :
    let hL := uv_transformed_generator_integrable h ha hsmall hr hm
    let F := dressedFundamental a d.P d.KoscRot d.KremRot hL
    (∀ x ∈ Ioi a, HasDerivAt (restoredFundamental d.rawFrame F)
      (d.rawGenerator x * restoredFundamental d.rawFrame F x) x) ∧
    (∀ x ∈ Ioi a, (covariance4Uncertainty
      (symplecticVacuumCovariance (restoredFundamental d.rawFrame F x))).PosSemidef) ∧
    (∀ x ∈ Ioi a, ∃ C b : ℝ, 0 ≤ C ∧ a < b ∧
      (∀ t ≥ b, ‖restoredFlow d.rawFrame F x t * Sigma t *
        (restoredFlow d.rawFrame F x t).transpose -
        symplecticVacuumCovariance (restoredFundamental d.rawFrame F x)‖ ≤ C*(d.epsUV t+eps t)) ∧
      Tendsto (fun t => restoredFlow d.rawFrame F x t * Sigma t *
        (restoredFlow d.rawFrame F x t).transpose) atTop
        (𝓝 (symplecticVacuumCovariance (restoredFundamental d.rawFrame F x)))) := by
  dsimp only
  obtain ⟨ht,hd,hs,hb⟩ := uv_canonical_quantitative_construction h ha hsmall hr hm hco hcL hK
  refine ⟨?_,?_,?_⟩
  · intro x hx
    exact uv_restoredFundamental_hasDerivAt h hTheta (ha.trans_lt hx) (hd x hx)
  · intro x hx
    exact restoredLimit_uncertainty (uv_rawFrame_symplectic d x) (hs x hx)
  · intro x _hx
    have hC : 0 ≤ uvLinearConstant cK := by
      unfold uvLinearConstant
      have := h.cK_nonneg
      positivity
    apply raw_state_bound_of_normalized_tail d h hC ht hs _ Sigma eps hIn hEps x
    obtain ⟨b,hba,hbb⟩ := hb
    exact ⟨b,hba,fun t ht => (hbb t ht).1⟩

end Inflation

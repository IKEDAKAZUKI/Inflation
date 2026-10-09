import Inflation.Ultraviolet.IntegrableDressing
import Inflation.Analysis.DressedEstimates
import Inflation.Symplectic.NormalizedUniqueness

namespace Inflation
open MeasureTheory Set Filter Topology
open scoped Matrix.Norms.L2Operator

/-- A fixed linearization constant, independent of preparation scale. -/
noncomputable def uvLinearConstant (cK : ℝ) : ℝ :=
  1 + (3 / 2 : ℝ) * Real.exp 1 * (2 * cK + 3)

lemma exp_sub_one_le_exp_one_mul {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    Real.exp t - 1 ≤ Real.exp 1 * t := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-t)) (Real.exp_pos t).le
  have he : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
  rw [he] at h
  have hm := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h1) h0
  nlinarith

/-- Tail bound for the actual transformed coefficient, including rotation
of the remainder and restriction to the physical half-line. -/
theorem uv_transformed_tail_bound {d : UVKernelData} {xMin cK a x : ℝ}
    (h : UVHypotheses d xMin cK) (ha : xMin ≤ a) (hx : a ≤ x)
    (hsmall : ∀ u ∈ Ici a, ‖d.P u‖ ≤ (1 / 2 : ℝ))
    (hr : AEStronglyMeasurable d.KremRot (volume.restrict (Ici a)))
    (hm : AEStronglyMeasurable
      (fun u => nearIdentityGenerator (d.P u) (d.KoscRot u) (d.KremRot u))
      (volume.restrict (Ici a))) :
    (∫ u in Ioi x, ‖nearIdentityGenerator (d.P u) (d.KoscRot u) (d.KremRot u)‖) ≤
      (2 * cK + 3) * (d.epsOsc x + d.epsRem x) := by
  have hxMin := ha.trans hx
  have hri := uv_rotated_remainder_integrable h hxMin
    (hr.mono_set (Ici_subset_Ici.mpr hx))
  have hrem := h.remIntegrable.mono_set (Ici_subset_Ici.mpr hxMin)
  have hrt : (∫ u in Ici x, ‖d.KremRot u‖) ≤ d.epsRem x := by
    apply le_trans _ (h.remTailBound x hxMin)
    apply integral_mono_ae hri.norm hrem.norm
    filter_upwards with u
    exact rotateKernel_opNorm_le (d.theta u) (d.Krem u)
  have hb := nearIdentity_generator_tail_bound
    (fun u (hu : u ∈ Ici x) => hsmall u (hx.trans hu))
    (fun u (hu : u ∈ Ici x) => h.multiplierEnvelope u (hxMin.trans hu))
    (h.multiplierIntegrable.mono_set (Ici_subset_Ici.mpr hxMin)) hri
    (hm.mono_set (Ici_subset_Ici.mpr hx))
    (h.multiplierTail x hxMin) hrt
  rw [integral_Ici_eq_integral_Ioi] at hb
  apply hb.trans
  nlinarith [h.epsOsc_nonneg x hxMin]

/-- Quantitative estimate for exactly the constructed function, not another
existentially supplied fundamental matrix. -/
theorem uv_canonical_linear_bound {d : UVKernelData} {xMin cK a x : ℝ}
    (h : UVHypotheses d xMin cK) (ha : xMin ≤ a) (hx : a ≤ x)
    (hsmall : ∀ u ∈ Ici a, ‖d.P u‖ ≤ (1 / 2 : ℝ))
    (hr : AEStronglyMeasurable d.KremRot (volume.restrict (Ici a)))
    (hm : AEStronglyMeasurable
      (fun u => nearIdentityGenerator (d.P u) (d.KoscRot u) (d.KremRot u))
      (volume.restrict (Ici a)))
    (htail : (2 * cK + 3) * (d.epsOsc x + d.epsRem x) ≤ 1) :
    let hL := uv_transformed_generator_integrable h ha hsmall hr hm
    ‖dressedFundamental a d.P d.KoscRot d.KremRot hL x - 1‖ ≤
      uvLinearConstant cK * (d.epsOsc x + d.epsRem x) := by
  dsimp only
  let hL := uv_transformed_generator_integrable h ha hsmall hr hm
  let t := ∫ u in Ioi x, ‖nearIdentityGenerator (d.P u) (d.KoscRot u) (d.KremRot u)‖
  have ht0 : 0 ≤ t := integral_nonneg (fun _ => norm_nonneg _)
  have htb := uv_transformed_tail_bound h ha hx hsmall hr hm
  have he := exp_sub_one_le_exp_one_mul ht0 (htb.trans htail)
  have hlin : Real.exp t - 1 ≤ Real.exp 1 * ((2*cK+3)*(d.epsOsc x+d.epsRem x)) :=
    he.trans (mul_le_mul_of_nonneg_left htb (Real.exp_pos 1).le)
  have hprod := mul_le_mul (show 1 + ‖d.P x‖ ≤ (3/2:ℝ) by linarith [hsmall x hx])
    hlin (sub_nonneg.mpr (Real.one_le_exp_iff.mpr ht0)) (by norm_num : (0:ℝ) ≤ 3/2)
  have hb := dressedFundamental_tail_bound a d.P d.KoscRot d.KremRot hL hx
  have hp := h.oscillatoryPrimitiveBound x (ha.trans hx)
  have ho := h.epsRem_nonneg x (ha.trans hx)
  dsimp [uvLinearConstant]
  change ‖dressedFundamental a d.P d.KoscRot d.KremRot hL x - 1‖ ≤ _
  change ‖dressedFundamental a d.P d.KoscRot d.KremRot hL x - 1‖ ≤
    ‖d.P x‖ + (1 + ‖d.P x‖) * (Real.exp t - 1) at hb
  nlinarith

/-- One and the same canonical F carries existence, ODE, symplecticity and
both forward/inverse quantitative estimates. Integrability is derived here. -/
theorem uv_canonical_quantitative_construction {d : UVKernelData} {xMin cK a : ℝ}
    (h : UVHypotheses d xMin cK) (ha : xMin ≤ a)
    (hsmall : ∀ x ∈ Ici a, ‖d.P x‖ ≤ (1 / 2 : ℝ))
    (hr : AEStronglyMeasurable d.KremRot (volume.restrict (Ici a)))
    (hm : AEStronglyMeasurable
      (fun x => nearIdentityGenerator (d.P x) (d.KoscRot x) (d.KremRot x))
      (volume.restrict (Ici a)))
    (hco : ContinuousOn d.KoscRot (Ioi xMin))
    (hcL : ContinuousOn
      (fun x => nearIdentityGenerator (d.P x) (d.KoscRot x) (d.KremRot x)) (Ioi a))
    (hK : ∀ x ∈ Ioi a, (d.KoscRot x + d.KremRot x).transpose * omega4 +
      omega4 * (d.KoscRot x + d.KremRot x) = 0) :
    let hL := uv_transformed_generator_integrable h ha hsmall hr hm
    let F := dressedFundamental a d.P d.KoscRot d.KremRot hL
    Tendsto F atTop (𝓝 (1 : Mat4)) ∧
    (∀ x ∈ Ioi a, HasDerivAt F ((d.KoscRot x + d.KremRot x) * F x) x) ∧
    (∀ x ∈ Ioi a, IsPaperSymplectic (F x)) ∧
    (∃ b ≥ a, ∀ x ≥ b,
      ‖F x - 1‖ ≤ uvLinearConstant cK * (d.epsOsc x + d.epsRem x) ∧
      ‖(F x)⁻¹ - 1‖ ≤ uvLinearConstant cK * (d.epsOsc x + d.epsRem x)) := by
  dsimp only
  let hL := uv_transformed_generator_integrable h ha hsmall hr hm
  let F := dressedFundamental a d.P d.KoscRot d.KremRot hL
  have hdP : ∀ x ∈ Ioi a, HasDerivAt d.P (-d.KoscRot x) x := by
    intro x hx
    exact oscillatoryPrimitive_derivative_on_domain h hco (ha.trans_lt hx)
  have hs : ∀ x ∈ Ioi a, IsPaperSymplectic (F x) :=
    dressedFundamental_symplectic a d.P d.KoscRot d.KremRot hL hcL
      (fun x (hx : x ∈ Ioi a) => hsmall x (Ioi_subset_Ici_self hx)) hdP (oscillatoryPrimitive_tendsto_zero h) hK
  refine ⟨dressedFundamental_tendsto a d.P d.KoscRot d.KremRot hL
    (oscillatoryPrimitive_tendsto_zero h), ?_, hs, ?_⟩
  · intro x hx
    exact dressedFundamental_hasDerivAt a d.P d.KoscRot d.KremRot hL hcL hx
      (hsmall x (Ioi_subset_Ici_self hx)) (hdP x hx)
  · have ht : Tendsto (fun x => (2*cK+3)*(d.epsOsc x+d.epsRem x)) atTop (𝓝 (0:ℝ)) := by
      simpa using (h.epsOsc_tends.add h.epsRem_tends).const_mul (2*cK+3)
    obtain ⟨b, hb⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)))
    refine ⟨max b (a+1), by linarith [le_max_right b (a+1)], ?_⟩
    intro x hx
    have hxa : a < x := by linarith [le_max_right b (a+1)]
    have hxb := (le_max_left b (a+1)).trans hx
    have hf := uv_canonical_linear_bound h ha hxa.le hsmall hr hm (hb x hxb).le
    exact ⟨hf, by rw [paperSymplectic_inverse_error_norm (hs x hxa)]; exact hf⟩

/-- The explicit construction does not depend on where the admissible
near-identity tail was cut. No extension of near-identity smallness is used. -/
theorem dressedFundamental_cutoff_independent
    (a b : ℝ) (P Ko Kr : ℝ → Mat4)
    (ha : IntegrableOn (fun x => nearIdentityGenerator (P x) (Ko x) (Kr x)) (Ioi a))
    (hb : IntegrableOn (fun x => nearIdentityGenerator (P x) (Ko x) (Kr x)) (Ioi b))
    (hca : ContinuousOn (fun x => nearIdentityGenerator (P x) (Ko x) (Kr x)) (Ioi a))
    (hcb : ContinuousOn (fun x => nearIdentityGenerator (P x) (Ko x) (Kr x)) (Ioi b))
    (hpa : ∀ x ∈ Ioi a, ‖P x‖ ≤ (1/2:ℝ))
    (hpb : ∀ x ∈ Ioi b, ‖P x‖ ≤ (1/2:ℝ))
    (hda : ∀ x ∈ Ioi a, HasDerivAt P (-Ko x) x)
    (hdb : ∀ x ∈ Ioi b, HasDerivAt P (-Ko x) x)
    (ht : Tendsto P atTop (𝓝 (0:Mat4)))
    (hK : ∀ x ∈ Ioi a, (Ko x+Kr x).transpose*omega4+omega4*(Ko x+Kr x)=0) :
    ∀ x ∈ Ioi (max a b),
      dressedFundamental a P Ko Kr ha x = dressedFundamental b P Ko Kr hb x := by
  apply normalized_fundamental_unique
    (K := fun x => Ko x+Kr x)
  · intro x hx
    exact dressedFundamental_hasDerivAt a P Ko Kr ha hca hx (hpa x hx) (hda x hx)
  · intro x hx
    exact dressedFundamental_hasDerivAt b P Ko Kr hb hcb hx (hpb x hx) (hdb x hx)
  · exact hK
  · exact dressedFundamental_tendsto a P Ko Kr ha ht
  · exact dressedFundamental_tendsto b P Ko Kr hb ht

end Inflation

import Inflation.Ultraviolet.ActualSubsequences

namespace Inflation
open Filter Topology Set MeasureTheory
open scoped Matrix.Norms.L2Operator

/-- The finite final scale is chosen from normalization, not supplied with a
smallness certificate. Concrete MS kernel hypotheses remain a separate input. -/
theorem uv_constant_turn_separation {d : UVKernelData} {xMin cK a : ℝ}
    (h : UVHypotheses d xMin cK) (ha : xMin ≤ a)
    (hsmall : ∀ t ∈ Ici a, ‖d.P t‖ ≤ (1/2 : ℝ))
    (hr : AEStronglyMeasurable d.KremRot (volume.restrict (Ici a)))
    (hm : AEStronglyMeasurable
      (fun t => nearIdentityGenerator (d.P t) (d.KoscRot t) (d.KremRot t))
      (volume.restrict (Ici a)))
    (hco : ContinuousOn d.KoscRot (Ioi xMin))
    (hcL : ContinuousOn
      (fun t => nearIdentityGenerator (d.P t) (d.KoscRot t) (d.KremRot t)) (Ioi a))
    (hK : ∀ t > a, (d.KoscRot t + d.KremRot t).transpose * omega4 +
      omega4 * (d.KoscRot t + d.KremRot t) = 0)
    (hTheta : ContinuousOn (fun u => d.r u/u) (Ioi xMin))
    (hconstant : ∀ u, d.r u = d.rInf) :
    let hL := uv_transformed_generator_integrable h ha hsmall hr hm
    let F := dressedFundamental a d.P d.KoscRot d.KremRot hL
    let W := restoredFundamental d.rawFrame F
    ∃ x > a, 0 < x ∧ ‖F x - 1‖ < (1/2 : ℝ) ∧
      (∀ phi : ℝ, Tendsto
        (fun j => fundamentalFlow W x (preparationSubsequence x d.rInf phi j) *
          ((1/2 : ℝ) • (1 : Mat4)) *
          (fundamentalFlow W x (preparationSubsequence x d.rInf phi j)).transpose)
        atTop (𝓝 (symplecticVacuumCovariance (W x)))) ∧
      (∀ phi : ℝ, Tendsto
        (fun j => flowResponse W x (preparationSubsequence x d.rInf phi j))
        atTop (𝓝 (Matrix.det (systemBlock (W x * bsRotation4 (-d.theta x - phi)))))) ∧
      ¬ ∃ L, Tendsto (flowResponse W x) atTop (𝓝 L) := by
  dsimp only
  let F := dressedFundamental a d.P d.KoscRot d.KremRot
    (uv_transformed_generator_integrable h ha hsmall hr hm)
  let W := restoredFundamental d.rawFrame F
  obtain ⟨htF, _hd, hsF, _b, _hba, _hb⟩ :=
    uv_canonical_quantitative_construction h ha hsmall hr hm hco hcL hK
  have hn : Tendsto (fun t => ‖F t - 1‖) atTop (𝓝 (0 : ℝ)) := by
    have hOne : Tendsto (fun _ : ℝ => (1 : Mat4)) atTop (𝓝 (1 : Mat4)) := tendsto_const_nhds
    simpa only [sub_self, norm_zero] using (htF.sub hOne).norm
  obtain ⟨x, hxa, hnorm⟩ := ((eventually_gt_atTop a).and
    (hn.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2)))).exists
  have hx : 0 < x := h.xMin_pos.trans_le ha |>.trans hxa
  have htail : ∀ u > a, W u = restoredFundamental d.rawFrame F u := fun _ _ => rfl
  have hall := uv_canonical_raw_state h ha hsmall hr hm hco hcL hK hTheta
    (fun _ => (1/2 : ℝ) • (1 : Mat4)) (fun _ => 0)
    (fun _ _ => by simp) tendsto_const_nhds
  obtain ⟨_C, _b, _hC, _hb, _hbound, hstate⟩ := hall.2.2 x hxa
  have htstate : Tendsto (fun t => fundamentalFlow W x t *
      ((1/2 : ℝ) • (1 : Mat4)) * (fundamentalFlow W x t).transpose)
      atTop (𝓝 (symplecticVacuumCovariance (W x))) := by
    simpa only [restoredFlow_eq_fundamentalFlow] using hstate
  refine ⟨x, hxa, hx, hnorm, ?_, ?_, ?_⟩
  · intro phi
    exact htstate.comp (preparationSubsequence_tendsto_atTop hx h.rInf_ne_zero)
  · intro phi
    exact constant_turn_response_subsequence hconstant h.rInf_ne_zero hx h.xStar_pos
      hsF htF htail phi
  · exact constant_turn_response_nonlimit hconstant h.rInf_ne_zero hx h.xStar_pos
      hsF htF htail hxa hnorm

end Inflation

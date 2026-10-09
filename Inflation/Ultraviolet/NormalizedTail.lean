import Inflation.Analysis.L1Hamiltonian
import Inflation.Ultraviolet.CanonicalEstimates

set_option maxHeartbeats 800000

namespace Inflation
open MeasureTheory Set Filter Topology
open scoped Matrix.Norms.L2Operator

/-- The original dressed Volterra construction satisfies the true L1/AC
ODE. No new definition of the fundamental matrix or coefficient continuity. -/
theorem dressedFundamental_ac_and_ae (a : ℝ) (P Ko Kr : ℝ → Mat4)
    (hL : IntegrableOn (fun t => nearIdentityGenerator (P t) (Ko t) (Kr t)) (Ioi a))
    (hP : LocallyACMatrixOnIoi P a)
    (hdP : ∀ᵐ t,a<t → HasDerivAt P (-Ko t) t)
    (hsmall : ∀ t>a,‖P t‖ ≤ (1/2:ℝ)) :
    LocallyACMatrixOnIoi (dressedFundamental a P Ko Kr hL) a ∧
    (∀ᵐ t,a<t → HasDerivAt (dressedFundamental a P Ko Kr hL)
      ((Ko t+Kr t)*dressedFundamental a P Ko Kr hL t) t) := by
  let Z := normalizedHalfLineSolution a (fun t => nearIdentityGenerator (P t) (Ko t) (Kr t)) hL
  have hZ := normalizedHalfLine_ac_and_ae hL
  constructor
  · intro b c hb hc
    exact ac_matrix_mul ((ac_constant (1:Mat4) b c).fun_sub (hP b c hb hc)) (hZ.1 b c hb hc)
  · filter_upwards [hdP,hZ.2] with t hp hz
    intro ht
    have hq : HasDerivAt (fun u => (1:Mat4)-P u) (Ko t) t := by
      convert! (hasDerivAt_const t (1:Mat4)).sub (hp ht) using 1 <;> simp
    have hd := hq.mul (hz ht)
    have he : Ko t*Z t+(1-P t)*(nearIdentityGenerator (P t) (Ko t) (Kr t)*Z t)=
        (Ko t+Kr t)*((1-P t)*Z t) := by
      rw [← mul_assoc (1-P t),nearIdentity_generator_factorization (hsmall t ht)]
      noncomm_ring
    change HasDerivAt (dressedFundamental a P Ko Kr hL)
      (Ko t*Z t+(1-P t)*(nearIdentityGenerator (P t) (Ko t) (Kr t)*Z t)) t at hd
    rwa [he] at hd

/-- Canonical UV theorem at original local-L1/AC regularity on its tail:
existence, normalized limit, a.e. ODE, everywhere symplecticity and quantitative
forward/inverse estimates are derived from the actual kernel hypotheses. -/
theorem uv_L1_canonical_tail {d : UVKernelData} {xMin cK a : ℝ}
    (h : UVHypotheses d xMin cK) (ha : xMin ≤ a)
    (hsmall : ∀ t∈Ici a,‖d.P t‖ ≤ (1/2:ℝ))
    (hr : AEStronglyMeasurable d.KremRot (volume.restrict (Ici a)))
    (hm : AEStronglyMeasurable
      (fun t => nearIdentityGenerator (d.P t) (d.KoscRot t) (d.KremRot t))
      (volume.restrict (Ici a)))
    (hK : ∀ᵐ t,a<t → (d.KoscRot t+d.KremRot t).transpose*omega4+
      omega4*(d.KoscRot t+d.KremRot t)=0) :
    let hL := uv_transformed_generator_integrable h ha hsmall hr hm
    let F := dressedFundamental a d.P d.KoscRot d.KremRot hL
    LocallyACMatrixOnIoi F a ∧
    (∀ᵐ t,a<t → HasDerivAt F ((d.KoscRot t+d.KremRot t)*F t) t) ∧
    (∀ t>a,IsPaperSymplectic (F t)) ∧ Tendsto F atTop (𝓝 (1:Mat4)) ∧
    (∃ b≥a,∀ t≥b,‖F t-1‖ ≤ uvLinearConstant cK*(d.epsOsc t+d.epsRem t) ∧
      ‖(F t)⁻¹-1‖ ≤ uvLinearConstant cK*(d.epsOsc t+d.epsRem t)) := by
  dsimp only
  let hL := uv_transformed_generator_integrable h ha hsmall hr hm
  let F := dressedFundamental a d.P d.KoscRot d.KremRot hL
  have hPAC := improperMatrixPrimitive_locallyAC h.oscillatoryLocallyIntegrable h.oscillatoryPrimitiveExists
  have hPae := improperMatrixPrimitive_ae_derivative h.oscillatoryLocallyIntegrable h.oscillatoryPrimitiveExists
  have hF := dressedFundamental_ac_and_ae a d.P d.KoscRot d.KremRot hL
    (fun b c hb hc => hPAC b c (ha.trans_lt hb) (ha.trans_lt hc))
    (hPae.mono (fun t ht ht0 => ht (ha.trans_lt ht0))) (fun t ht => hsmall t ht.le)
  have ht := dressedFundamental_tendsto a d.P d.KoscRot d.KremRot hL (oscillatoryPrimitive_tendsto_zero h)
  have hs := ac_normalized_symplectic hF.1 hF.2 hK ht
  refine ⟨hF.1,hF.2,hs,ht,?_⟩
  have he : Tendsto (fun t => (2*cK+3)*(d.epsOsc t+d.epsRem t)) atTop (𝓝 (0:ℝ)) := by
    simpa using (h.epsOsc_tends.add h.epsRem_tends).const_mul (2*cK+3)
  obtain ⟨b,hb⟩ := eventually_atTop.mp (he.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)))
  refine ⟨max b (a+1),by linarith [le_max_right b (a+1)],?_⟩
  intro t htb
  have hta : a<t := by linarith [le_max_right b (a+1)]
  have hlin := uv_canonical_linear_bound h ha hta.le hsmall hr hm (hb t ((le_max_left _ _).trans htb)).le
  exact ⟨hlin,by rw [paperSymplectic_inverse_error_norm (hs t hta)]; exact hlin⟩

/-- The same L1 canonical tail is unique among ALL locally absolutely
continuous normalized solutions of the source Hamiltonian equation. -/
theorem uv_L1_canonical_unique {d : UVKernelData} {xMin cK a : ℝ}
    (h : UVHypotheses d xMin cK) (ha : xMin ≤ a)
    (hsmall : ∀ t∈Ici a,‖d.P t‖ ≤ (1/2:ℝ))
    (hr : AEStronglyMeasurable d.KremRot (volume.restrict (Ici a)))
    (hm : AEStronglyMeasurable
      (fun t => nearIdentityGenerator (d.P t) (d.KoscRot t) (d.KremRot t))
      (volume.restrict (Ici a)))
    (hK : ∀ᵐ t,a<t → (d.KoscRot t+d.KremRot t).transpose*omega4+
      omega4*(d.KoscRot t+d.KremRot t)=0)
    {G : ℝ → Mat4} (hG : LocallyACMatrixOnIoi G a)
    (hdG : ∀ᵐ t,a<t → HasDerivAt G ((d.KoscRot t+d.KremRot t)*G t) t)
    (htG : Tendsto G atTop (𝓝 (1:Mat4))) :
    ∀ t>a,dressedFundamental a d.P d.KoscRot d.KremRot
      (uv_transformed_generator_integrable h ha hsmall hr hm) t=G t := by
  have hF := uv_L1_canonical_tail h ha hsmall hr hm hK
  exact ac_normalized_solution_unique hF.1 hG hF.2.1 hdG hK hF.2.2.2.1 htG

end Inflation

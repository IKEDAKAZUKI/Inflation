import Inflation.Symplectic.FiniteExtension
import Inflation.Ultraviolet.CovarianceEstimates

namespace Inflation
open MeasureTheory Set Filter Topology
open scoped Matrix.Norms.L2Operator ComplexOrder

/-- Extend the raw fundamental matrix, not the near-identity factor. -/
theorem raw_state_at_positive_scale_of_tail
    (d : UVKernelData) {F : ℝ → Mat4} {xMin cK a C0 : ℝ}
    (h : UVHypotheses d xMin cK) (ha : xMin ≤ a) (hC0 : 0 ≤ C0)
    (htF : Tendsto F atTop (𝓝 (1:Mat4)))
    (hsF : ∀ x ∈ Ioi a, IsPaperSymplectic (F x))
    (hbF : ∃ b ≥ a, ∀ t ≥ b, ‖F t-1‖ ≤ C0*(d.epsOsc t+d.epsRem t))
    (hdW : ∀ x ∈ Ioi a, HasDerivAt (restoredFundamental d.rawFrame F)
      (d.rawGenerator x * restoredFundamental d.rawFrame F x) x)
    (hcRaw : ContinuousOn d.rawGenerator (Ioi 0))
    (hRaw : ∀ x ∈ Ioi 0, (d.rawGenerator x).transpose*omega4+omega4*d.rawGenerator x=0)
    (Sigma : ℝ → Mat4) (eps : ℝ → ℝ)
    (hIn : ∀ t ≥ xMin, ‖Sigma t-(1/2:ℝ) • (1:Mat4)‖ ≤ eps t)
    (hEps : Tendsto eps atTop (𝓝 0)) {x : ℝ} (hx : 0<x) :
    ∃ c : ℝ, ∃ W : ℝ → Mat4, 0<c ∧ c<x ∧ c≤a ∧
      (∀ u ∈ Ioi c, HasDerivAt W (d.rawGenerator u*W u) u) ∧
      (∀ u ∈ Ioi c, IsPaperSymplectic (W u)) ∧
      (∀ u ∈ Ioi a, W u=restoredFundamental d.rawFrame F u) ∧
      (covariance4Uncertainty (symplecticVacuumCovariance (W x))).PosSemidef ∧
      (∃ C b : ℝ, 0≤C ∧ x<b ∧
        (∀ t ≥ b, ‖fundamentalFlow W x t * Sigma t * (fundamentalFlow W x t).transpose -
          symplecticVacuumCovariance (W x)‖ ≤ C*(d.epsUV t+eps t)) ∧
        Tendsto (fun t => fundamentalFlow W x t * Sigma t * (fundamentalFlow W x t).transpose)
          atTop (𝓝 (symplecticVacuumCovariance (W x)))) := by
  let c := min a (x/2)
  have hapos : 0<a := h.xMin_pos.trans_le ha
  have hc0 : 0<c := lt_min hapos (by positivity)
  have hca : c≤a := min_le_left _ _
  have hcx : c<x := (min_le_right _ _).trans_lt (by linarith)
  obtain ⟨W,hd,hs,heTail⟩ := hamiltonian_fundamental_extend hc0 hca
    (show a<a+1 by linarith) hcRaw hRaw hdW
    (fun u hu => restoredFundamental_symplectic (uv_rawFrame_symplectic d u) (hsF u hu))
  let J : ℝ → Mat4 := fun u => (d.rawFrame u)⁻¹*W u
  have heW : restoredFundamental d.rawFrame J = W := by
    funext u
    change d.rawFrame u*((d.rawFrame u)⁻¹*W u)=W u
    rw [← mul_assoc,paperSymplectic_mul_inv (uv_rawFrame_symplectic d u),one_mul]
  have heJ : ∀ u ∈ Ioi a, J u=F u := by
    intro u hu
    change (d.rawFrame u)⁻¹*W u=F u
    rw [heTail u hu]
    change (d.rawFrame u)⁻¹*(d.rawFrame u*F u)=F u
    rw [← mul_assoc,paperSymplectic_inv_mul (uv_rawFrame_symplectic d u),one_mul]
  have htJ : Tendsto J atTop (𝓝 (1:Mat4)) := by
    apply htF.congr'
    filter_upwards [eventually_gt_atTop a] with u hu
    exact (heJ u hu).symm
  have hsJ : ∀ u ∈ Ioi c, IsPaperSymplectic (J u) := by
    intro u hu
    exact paperSymplectic_mul (paperSymplectic_inverse (uv_rawFrame_symplectic d u)) (hs u hu)
  have hbJ : ∃ b≥c, ∀ u≥b, ‖J u-1‖≤C0*(d.epsOsc u+d.epsRem u) := by
    obtain ⟨b0,hba,hbb⟩ := hbF
    refine ⟨max b0 (a+1),?_,?_⟩
    · exact hca.trans (hba.trans (le_max_left _ _))
    · intro u hu
      have hua : a<u := by linarith [le_max_right b0 (a+1)]
      rw [heJ u hua]
      exact hbb u ((le_max_left _ _).trans hu)
  obtain ⟨C,b,hC,_hcb,hbound,hlimit⟩ := raw_state_bound_of_normalized_tail d h hC0 htJ hsJ
    hbJ Sigma eps hIn hEps x
  have heS : ∀ u v, restoredFlow d.rawFrame J u v=fundamentalFlow W u v := by
    intro u v
    rw [restoredFlow_eq_fundamentalFlow,heW]
  simp only [heS,heW] at hbound hlimit
  refine ⟨c,W,hc0,hcx,hca,hd,hs,heTail,symplecticVacuum_uncertainty (hs x hcx),?_⟩
  refine ⟨C,max b (x+1),hC,?_,?_,hlimit⟩
  · linarith [le_max_right b (x+1)]
  · intro t ht
    exact hbound t ((le_max_left _ _).trans ht)

/-- State-side estimate at every positive fixed final scale. All coefficient
conditions remain explicit; this is not the concrete MS/BD/channel theorem. -/
theorem uv_canonical_raw_state_positive_scale {d : UVKernelData} {xMin cK a : ℝ}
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
    (hTheta : ContinuousOn (fun u => d.r u/u) (Ioi xMin))
    (hcRaw : ContinuousOn d.rawGenerator (Ioi 0))
    (hRaw : ∀ x ∈ Ioi 0, (d.rawGenerator x).transpose*omega4+omega4*d.rawGenerator x=0)
    (Sigma : ℝ → Mat4) (eps : ℝ → ℝ)
    (hIn : ∀ t ≥ xMin, ‖Sigma t-(1/2:ℝ) • (1:Mat4)‖ ≤ eps t)
    (hEps : Tendsto eps atTop (𝓝 0)) :
    let hL := uv_transformed_generator_integrable h ha hsmall hr hm
    let F := dressedFundamental a d.P d.KoscRot d.KremRot hL
    ∀ x>0, ∃ c : ℝ, ∃ W : ℝ → Mat4, 0<c ∧ c<x ∧ c≤a ∧
      (∀ u ∈ Ioi c, HasDerivAt W (d.rawGenerator u*W u) u) ∧
      (∀ u ∈ Ioi c, IsPaperSymplectic (W u)) ∧
      (∀ u ∈ Ioi a, W u=restoredFundamental d.rawFrame F u) ∧
      (covariance4Uncertainty (symplecticVacuumCovariance (W x))).PosSemidef ∧
      (∃ C b : ℝ, 0≤C ∧ x<b ∧
        (∀ t ≥ b, ‖fundamentalFlow W x t * Sigma t * (fundamentalFlow W x t).transpose -
          symplecticVacuumCovariance (W x)‖ ≤ C*(d.epsUV t+eps t)) ∧
        Tendsto (fun t => fundamentalFlow W x t * Sigma t * (fundamentalFlow W x t).transpose)
          atTop (𝓝 (symplecticVacuumCovariance (W x)))) := by
  dsimp only
  obtain ⟨ht,hd,hs,hb⟩ := uv_canonical_quantitative_construction h ha hsmall hr hm hco hcL hK
  intro x hx
  have hC : 0≤uvLinearConstant cK := by
    unfold uvLinearConstant
    have := h.cK_nonneg
    positivity
  apply raw_state_at_positive_scale_of_tail d h ha hC ht hs _
    (fun u hu => uv_restoredFundamental_hasDerivAt h hTheta (ha.trans_lt hu) (hd u hu))
    hcRaw hRaw Sigma eps hIn hEps hx
  obtain ⟨b,hba,hbb⟩ := hb
  exact ⟨b,hba,fun t ht => (hbb t ht).1⟩

end Inflation

namespace Inflation
open Set Filter Topology
open scoped Matrix.Norms.L2Operator

/-- Two raw extensions agreeing on the tail agree throughout the common
physical domain. This removes the finite-propagation cutoff choice. -/
theorem raw_extensions_agree {W V K : ℝ → Mat4} {c e a : ℝ}
    (hW : ∀ x>c,HasDerivAt W (K x*W x) x)
    (hV : ∀ x>e,HasDerivAt V (K x*V x) x)
    (hs : ∀ x>c,IsPaperSymplectic (W x))
    (hK : ∀ x>c,(K x).transpose*omega4+omega4*K x=0)
    (htail : ∀ x>a,W x=V x) : ∀ x>max c e,W x=V x := by
  let y := max a (max c e)+1
  have hya : a<y := by dsimp [y]; linarith [le_max_left a (max c e)]
  have hy : max c e<y := by dsimp [y]; linarith [le_max_right a (max c e)]
  have hcx {x : ℝ} (hx : x∈Ioi (max c e)) : c<x := (le_max_left c e).trans_lt hx
  have hex {x : ℝ} (hx : x∈Ioi (max c e)) : e<x := (le_max_right c e).trans_lt hx
  intro x hx
  exact (fundamental_solutions_eq_on_open isOpen_Ioi (convex_Ioi (max c e))
    (fun z hz => hW z (hcx hz)) (fun z hz => hV z (hex hz))
    (fun z hz => hs z (hcx hz)) (fun z hz => hK z (hcx hz))
    hy (htail y hya).symm x hx).symm

end Inflation

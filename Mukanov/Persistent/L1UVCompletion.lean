import Mukanov.Analysis.L1Hamiltonian
import Mukanov.Persistent.UVCompletion
import Mukanov.Persistent.UVStateChannelCompletion


namespace Mukanov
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

end Mukanov


set_option maxHeartbeats 800000

namespace Mukanov
open MeasureTheory Set Filter Topology
open scoped Matrix.Norms.L2Operator

lemma scalarPrimitive_locallyAC {g : ℝ → ℝ} {a b : ℝ}
    (hg : LocallyIntervalIntegrableOnIci g a) (hb : a ≤ b) :
    ∀ c d : ℝ,a<c → a<d →
      AbsolutelyContinuousOnInterval (fun x => ∫ u in b..x,g u) c d := by
  intro c d hc hd
  have hp := (hg c hc.le d hd.le).absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  apply ac_congr_on ((ac_constant (∫ u in b..c,g u) c d).fun_add hp)
  intro x hx
  exact intervalIntegral.integral_add_adjacent_intervals (hg b hb c hc.le)
    (hg c hc.le x (positive_of_mem_uIcc hc hd hx).le)

lemma scalarPrimitive_ae_derivative {g : ℝ → ℝ} {a b : ℝ}
    (hg : LocallyIntervalIntegrableOnIci g a) (hb : a ≤ b) :
    ∀ᵐ x,a<x → HasDerivAt (fun y => ∫ u in b..y,g u) (g x) x := by
  have hn (n : ℕ) : ∀ᵐ x,x ∈ uIcc a (b+n+1) →
      HasDerivAt (fun y => ∫ u in b..y,g u) (g x) x := by
    have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have hi := (hg a le_rfl (b+n+1) (by linarith)).ae_hasDerivAt_integral
    filter_upwards [hi] with x hx
    intro ht
    apply hx ht b
    rw [uIcc_of_le (by linarith : a ≤ b+n+1)]
    constructor <;> linarith
  have hall := ae_all_iff.mpr hn
  filter_upwards [hall] with x hx
  intro hxa
  obtain ⟨n,hn⟩ := exists_nat_gt (x-b)
  apply hx n
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  rw [uIcc_of_le (by linarith : a ≤ b+n+1)]
  constructor <;> linarith

lemma ac_comp_dist_bound {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    {f : ℝ → E} {a b C : ℝ} (hf : AbsolutelyContinuousOnInterval f a b)
    (g : E → F) (hC : 0 ≤ C) (hg : ∀ u v,dist (g u) (g v) ≤ C*dist u v) :
    AbsolutelyContinuousOnInterval (fun t => g (f t)) a b := by
  rw [absolutelyContinuousOnInterval_iff] at hf ⊢
  intro e he
  have hCp : 0<C+1 := by linarith
  obtain ⟨d,hd,h⟩ := hf (e/(C+1)) (div_pos he hCp)
  refine ⟨d,hd,?_⟩
  intro p hp hsmall
  have hsum := h p hp hsmall
  calc
    _ ≤ C*(∑ i ∈ Finset.range p.1,dist (f (p.2 i).1) (f (p.2 i).2)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun i _ => hg _ _)
    _ ≤ (C+1)*(∑ i ∈ Finset.range p.1,dist (f (p.2 i).1) (f (p.2 i).2)) :=
      mul_le_mul_of_nonneg_right (by linarith) (Finset.sum_nonneg (fun _ _ => dist_nonneg))
    _ < (C+1)*(e/(C+1)) := mul_lt_mul_of_pos_left hsum hCp
    _ = e := mul_div_cancel₀ e hCp.ne'

lemma bsRotation_ac {theta : ℝ → ℝ} {a b : ℝ}
    (ht : AbsolutelyContinuousOnInterval theta a b) :
    AbsolutelyContinuousOnInterval (fun x => bsRotation4 (theta x)) a b := by
  apply ac_comp_dist_bound ht bsRotation4 (by norm_num : (0:ℝ) ≤ 1)
  intro u v
  simpa only [dist_eq_norm,Real.norm_eq_abs,one_mul] using bsRotation4_lipschitz u v

/-- The phase is the original integral of the actual locally-L1 turn. -/
theorem uv_theta_ac_and_ae {d : UVKernelData} {xMin cK : ℝ} (h : UVHypotheses d xMin cK) :
    (∀ b c : ℝ,xMin<b → xMin<c → AbsolutelyContinuousOnInterval d.theta b c) ∧
    (∀ᵐ x,xMin<x → HasDerivAt d.theta (d.r x/(2*x)) x) := by
  have hc := scalarPrimitive_locallyAC h.turnLocallyIntegrable h.xStar_mem
  have hd := scalarPrimitive_ae_derivative h.turnLocallyIntegrable h.xStar_mem
  constructor
  · intro b c hb hc0
    exact (hc b c hb hc0).const_mul (1/2:ℝ)
  · filter_upwards [hd] with x hx
    intro hxa
    have hder := (hx hxa).const_mul (1/2:ℝ)
    convert! hder using 1 <;> ring

lemma uv_freeFrame_ac (d : UVKernelData) (a b : ℝ) :
    AbsolutelyContinuousOnInterval d.freeFrame a b := by
  have h : ContDiff ℝ 1 d.freeFrame := by unfold UVKernelData.freeFrame freeRotation4; fun_prop
  exact h.contDiffOn.absolutelyContinuousOnInterval

/-- Actual orthogonal/symplectic free-and-turn frame at local AC regularity. -/
theorem uv_rawFrame_ac {d : UVKernelData} {xMin cK : ℝ} (h : UVHypotheses d xMin cK) :
    LocallyACMatrixOnIoi d.rawFrame xMin := by
  intro b c hb hc
  exact ac_matrix_mul (uv_freeFrame_ac d b c) (bsRotation_ac ((uv_theta_ac_and_ae h).1 b c hb hc))

/-- The source raw-frame derivative derived a.e.; no continuity of the turn
profile is needed to differentiate its accumulated phase. -/
theorem uv_rawFrame_ae_derivative {d : UVKernelData} {xMin cK : ℝ} (h : UVHypotheses d xMin cK) :
    ∀ᵐ x,xMin<x → HasDerivAt d.rawFrame
      (d.rawGenerator x*d.rawFrame x-d.rawFrame x*(d.KoscRot x+d.KremRot x)) x := by
  filter_upwards [(uv_theta_ac_and_ae h).2] with x hx
  intro hxa
  have hb0 := (bsRotation4_hasDerivAt (d.theta x)).scomp x (hx hxa)
  have hb : HasDerivAt (fun u => bsRotation4 (d.theta u))
      ((d.r x/(2*x)) • BS4.kBS4*bsRotation4 (d.theta x)) x := by
    simpa only [Function.comp_def,Matrix.smul_mul] using hb0
  have hd := (uv_freeFrame_hasDerivAt d x).mul hb
  have hu : (d.freeFrame x).transpose*d.freeFrame x=1 := freeRotation4_orthogonal (x-d.xStar)
  have he : (-omega4*d.freeFrame x)*bsRotation4 (d.theta x)+
      d.freeFrame x*((d.r x/(2*x)) • BS4.kBS4*bsRotation4 (d.theta x))=
      d.rawGenerator x*d.rawFrame x-d.rawFrame x*(d.KoscRot x+d.KremRot x) := by
    unfold UVKernelData.rawGenerator UVKernelData.rawFrame
    have hg : (-omega4+d.freeFrame x*d.Gtilde x*(d.freeFrame x).transpose)*
        (d.freeFrame x*bsRotation4 (d.theta x))=
        -omega4*d.freeFrame x*bsRotation4 (d.theta x)+d.freeFrame x*d.Gtilde x*bsRotation4 (d.theta x) := by
      rw [Matrix.add_mul]
      simp only [mul_assoc]
      rw [← mul_assoc (d.freeFrame x).transpose,hu,one_mul]
    rw [hg,mul_assoc (d.freeFrame x) (bsRotation4 (d.theta x)),uv_rotation_kernel_cancellation]
    rw [h.decomposition x hxa.le]
    noncomm_ring
  rw [he] at hd
  exact hd

/-- Construct the original raw tail and restore the same Hamiltonian ODE. -/
theorem uv_L1_raw_tail {d : UVKernelData} {xMin cK a : ℝ}
    (h : UVHypotheses d xMin cK) (ha : xMin ≤ a)
    (hsmall : ∀ t∈Ici a,‖d.P t‖ ≤ (1/2:ℝ))
    (hr : AEStronglyMeasurable d.KremRot (volume.restrict (Ici a)))
    (hm : AEStronglyMeasurable
      (fun t => nearIdentityGenerator (d.P t) (d.KoscRot t) (d.KremRot t)) (volume.restrict (Ici a)))
    (hK : ∀ᵐ t,a<t → (d.KoscRot t+d.KremRot t).transpose*omega4+omega4*(d.KoscRot t+d.KremRot t)=0) :
    let hL := uv_transformed_generator_integrable h ha hsmall hr hm
    let F := dressedFundamental a d.P d.KoscRot d.KremRot hL
    LocallyACMatrixOnIoi (restoredFundamental d.rawFrame F) a ∧
    (∀ᵐ t,a<t → HasDerivAt (restoredFundamental d.rawFrame F)
      (d.rawGenerator t*restoredFundamental d.rawFrame F t) t) ∧
    (∀ t>a,IsPaperSymplectic (restoredFundamental d.rawFrame F t)) := by
  have hF := uv_L1_canonical_tail h ha hsmall hr hm hK
  have hFrame := uv_rawFrame_ac h
  constructor
  · intro b c hb hc
    exact ac_matrix_mul (hFrame b c (ha.trans_lt hb) (ha.trans_lt hc)) (hF.1 b c hb hc)
  constructor
  · filter_upwards [(uv_rawFrame_ae_derivative h),hF.2.1] with t hU hFt
    intro ht
    exact restoredFundamental_hasDerivAt (K := fun u => d.KoscRot u+d.KremRot u)
      (hU (ha.trans_lt ht)) (hFt ht)
  · intro t ht
    exact paperSymplectic_mul (uv_rawFrame_symplectic d t) (hF.2.2.1 t ht)

end Mukanov


namespace Mukanov
open MeasureTheory Set Filter Topology
open scoped Matrix.Norms.L2Operator

/-- The finite-interval definition of local L1 supplies actual measurable
representatives on the half-line; no measurability oracle is assumed. -/
lemma localIntervalL1_locallyIntegrableOn {f : ℝ → Mat4} {a : ℝ}
    (hf : LocallyIntervalIntegrableOnIci f a) : LocallyIntegrableOn f (Ici a) volume := by
  intro x hx
  change a ≤ x at hx
  refine ⟨Icc a (x+1),?_,?_⟩
  · apply mem_nhdsWithin.mpr
    refine ⟨Iio (x+1),isOpen_Iio,by simp,?_⟩
    intro y hy
    exact ⟨hy.2,hy.1.le⟩
  · exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : a ≤ x+1)).mp
      (hf a le_rfl (x+1) (by linarith))

lemma uv_tail_measurability {d : UVKernelData} {xMin cK a : ℝ}
    (h : UVHypotheses d xMin cK) (ha : xMin<a)
    (hsmall : ∀ t∈Ici a,‖d.P t‖ ≤ (1/2:ℝ)) :
    AEStronglyMeasurable d.KremRot (volume.restrict (Ici a)) ∧
    AEStronglyMeasurable (fun t => nearIdentityGenerator (d.P t) (d.KoscRot t) (d.KremRot t))
      (volume.restrict (Ici a)) := by
  have hP := locallyACMatrix_continuousOn
    (improperMatrixPrimitive_locallyAC h.oscillatoryLocallyIntegrable h.oscillatoryPrimitiveExists)
  have hPa : ContinuousOn d.P (Ici a) := hP.mono (fun t ht => ha.trans_le ht)
  have hp : AEStronglyMeasurable d.P (volume.restrict (Ici a)) :=
    hPa.aestronglyMeasurable measurableSet_Ici
  have hB : LocallyACMatrixOnIoi (fun t => bsRotation4 (d.theta t)) xMin :=
    fun b c hb hc => bsRotation_ac ((uv_theta_ac_and_ae h).1 b c hb hc)
  have hBm : LocallyACMatrixOnIoi (fun t => bsRotation4 (-d.theta t)) xMin :=
    fun b c hb hc => bsRotation_ac (((uv_theta_ac_and_ae h).1 b c hb hc).fun_neg)
  have hbc := (locallyACMatrix_continuousOn hB).mono (fun t ht => ha.trans_le ht)
  have hbmc := (locallyACMatrix_continuousOn hBm).mono (fun t ht => ha.trans_le ht)
  have hKr : AEStronglyMeasurable d.KremRot (volume.restrict (Ici a)) := by
    exact ((hbmc.aestronglyMeasurable measurableSet_Ici).mul
      (h.remIntegrable.mono_set (Ici_subset_Ici.mpr ha.le)).aestronglyMeasurable).mul
      (hbc.aestronglyMeasurable measurableSet_Ici)
  have hKo : AEStronglyMeasurable d.KoscRot (volume.restrict (Ici a)) :=
    ((localIntervalL1_locallyIntegrableOn h.oscillatoryLocallyIntegrable).mono_set
      (Ici_subset_Ici.mpr ha.le)).aestronglyMeasurable
  have hinvC : ContinuousOn (fun t => (1-d.P t)⁻¹) (Ici a) := by
    intro x hx
    have hu := nearIdentity_isUnit (hsmall x hx)
    have hi : ContinuousAt Ring.inverse (1-d.P x) := by
      simpa only [hu.unit_spec] using NormedRing.inverse_continuousAt hu.unit
    have hinner : ContinuousWithinAt (fun t : ℝ => (1:Mat4)-d.P t) (Ici a) x :=
      continuousWithinAt_const.sub (hPa x hx)
    have hcomp := hi.comp_continuousWithinAt (f := fun t : ℝ => (1:Mat4)-d.P t) (x := x) hinner
    simpa only [← Matrix.nonsing_inv_eq_ringInverse,Function.comp_def] using hcomp
  have hInv : AEStronglyMeasurable (fun t => (1-d.P t)⁻¹) (volume.restrict (Ici a)) :=
    hinvC.aestronglyMeasurable measurableSet_Ici
  refine ⟨hKr,?_⟩
  exact hInv.mul ((hKo.neg.mul hp).add (hKr.mul (aestronglyMeasurable_const.sub hp)))

/-- A genuinely symplectic moving frame transfers the a.e. Hamiltonian
identity from the raw generator to the dressed generator. -/
theorem hamiltonian_from_frame_derivative {U : ℝ → Mat4} {G K : Mat4} {x : ℝ}
    (hU : ∀ t,IsPaperSymplectic (U t))
    (hdU : HasDerivAt U (G*U x-U x*K) x)
    (hG : G.transpose*omega4+omega4*G=0) : K.transpose*omega4+omega4*K=0 := by
  have ht : HasDerivAt (fun t => (U t).transpose) (G*U x-U x*K).transpose x := by
    simpa only [Function.comp_def,transpose4CLM_apply] using
      transpose4CLM.hasFDerivAt.comp_hasDerivAt x hdU
  have hpair := (ht.mul_const omega4).mul hdU
  have heq : (fun t => (U t).transpose*omega4*U t)=(fun _ : ℝ => omega4) :=
    funext (fun t => paperSymplectic_transpose_form (hU t))
  change HasDerivAt (fun t => (U t).transpose*omega4*U t) _ x at hpair
  rw [heq] at hpair
  have hz := hpair.unique (hasDerivAt_const x omega4)
  have he : (G*U x-U x*K).transpose*omega4*U x+(U x).transpose*omega4*(G*U x-U x*K)=
      -K.transpose*omega4-omega4*K := by
    rw [Matrix.transpose_sub,Matrix.transpose_mul,Matrix.transpose_mul]
    calc
      _ = (U x).transpose*(G.transpose*omega4+omega4*G)*U x-
        K.transpose*((U x).transpose*omega4*U x)-((U x).transpose*omega4*U x)*K := by noncomm_ring
      _ = _ := by rw [hG,paperSymplectic_transpose_form (hU x)]; simp
  rw [he] at hz
  calc
    K.transpose*omega4+omega4*K = -(-K.transpose*omega4-omega4*K) := by noncomm_ring
    _ = 0 := by rw [hz]; simp

/-- The source raw Hamiltonian hypothesis, rather than an extra independent
Hamiltonian oracle for its dressed coefficient, supplies the transformed one. -/
theorem uv_rotated_hamiltonian_ae {d : UVKernelData} {xMin cK : ℝ}
    (h : UVHypotheses d xMin cK)
    (hG : ∀ᵐ t,0<t → (d.rawGenerator t).transpose*omega4+omega4*d.rawGenerator t=0) :
    ∀ᵐ t,xMin<t → (d.KoscRot t+d.KremRot t).transpose*omega4+
      omega4*(d.KoscRot t+d.KremRot t)=0 := by
  filter_upwards [uv_rawFrame_ae_derivative h,hG] with t hU hGt
  intro ht
  exact hamiltonian_from_frame_derivative (uv_rawFrame_symplectic d) (hU ht)
    (hGt (h.xMin_pos.trans ht))

/-- Existence of one source normalized L1 tail with every auxiliary
measurability and Hamiltonian condition discharged from the original data. -/
theorem uv_L1_tail_exists {d : UVKernelData} {xMin cK : ℝ}
    (h : UVHypotheses d xMin cK)
    (hG : ∀ᵐ t,0<t → (d.rawGenerator t).transpose*omega4+omega4*d.rawGenerator t=0) :
    ∃ a>xMin,∃ F : ℝ → Mat4,
      LocallyACMatrixOnIoi F a ∧
      (∀ᵐ t,a<t → HasDerivAt F ((d.KoscRot t+d.KremRot t)*F t) t) ∧
      (∀ t>a,IsPaperSymplectic (F t)) ∧ Tendsto F atTop (𝓝 (1:Mat4)) ∧
      (∃ b≥a,∀ t≥b,‖F t-1‖ ≤ uvLinearConstant cK*(d.epsOsc t+d.epsRem t) ∧
        ‖(F t)⁻¹-1‖ ≤ uvLinearConstant cK*(d.epsOsc t+d.epsRem t)) ∧
      LocallyACMatrixOnIoi (restoredFundamental d.rawFrame F) a ∧
      (∀ᵐ t,a<t → HasDerivAt (restoredFundamental d.rawFrame F)
        (d.rawGenerator t*restoredFundamental d.rawFrame F t) t) ∧
      (∀ t>a,IsPaperSymplectic (restoredFundamental d.rawFrame F t)) := by
  obtain ⟨b,hb,hsmall⟩ := uv_eventual_small_primitive h
  let a := max b (xMin+1)
  have ha : xMin<a := by dsimp [a]; linarith [le_max_right b (xMin+1)]
  have hsa : ∀ t∈Ici a,‖d.P t‖ ≤ (1/2:ℝ) := fun t ht => hsmall t ((le_max_left _ _).trans ht)
  have hm := uv_tail_measurability h ha hsa
  have hk := (uv_rotated_hamiltonian_ae h hG).mono (fun t ht hta => ht (ha.trans hta))
  let hL := uv_transformed_generator_integrable h ha.le hsa hm.1 hm.2
  let F := dressedFundamental a d.P d.KoscRot d.KremRot hL
  have hf := uv_L1_canonical_tail h ha.le hsa hm.1 hm.2 hk
  have hr := uv_L1_raw_tail h ha.le hsa hm.1 hm.2 hk
  exact ⟨a,ha,F,hf.1,hf.2.1,hf.2.2.1,hf.2.2.2.1,hf.2.2.2.2,hr.1,hr.2.1,hr.2.2⟩

end Mukanov


namespace Mukanov
open MeasureTheory Set Filter Topology
open scoped Matrix.Norms.L2Operator ComplexOrder

/-- A tail of the actual normalized F controls the same W at any positive
final scale. The extension does not replace its earlier final-time values. -/
theorem raw_state_bound_from_global_tail {d : UVKernelData} {xMin cK a C0 : ℝ}
    (h : UVHypotheses d xMin cK) (ha : 0<a) (hC0 : 0 ≤ C0)
    {F W : ℝ → Mat4} (hf : Tendsto F atTop (𝓝 (1:Mat4)))
    (hW : ∀ t>0,IsPaperSymplectic (W t))
    (ht : ∀ t>a,W t=restoredFundamental d.rawFrame F t)
    (hb : ∃ b≥a,∀ t≥b,‖F t-1‖ ≤ C0*(d.epsOsc t+d.epsRem t))
    (Sigma : ℝ → Mat4) (eps : ℝ → ℝ)
    (hIn : ∀ t≥xMin,‖Sigma t-(1/2:ℝ) • (1:Mat4)‖ ≤ eps t)
    (heps : Tendsto eps atTop (𝓝 (0:ℝ))) (x : ℝ) :
    ∃ C b : ℝ,0 ≤ C ∧ 0<b ∧
      (∀ t≥b,‖fundamentalFlow W x t*Sigma t*(fundamentalFlow W x t).transpose-
        symplecticVacuumCovariance (W x)‖ ≤ C*(d.epsUV t+eps t)) ∧
      Tendsto (fun t => fundamentalFlow W x t*Sigma t*(fundamentalFlow W x t).transpose)
        atTop (𝓝 (symplecticVacuumCovariance (W x))) := by
  let J := fun t => (d.rawFrame t)⁻¹*W t
  have hrestore : restoredFundamental d.rawFrame J=W := by
    funext t
    change d.rawFrame t*((d.rawFrame t)⁻¹*W t)=W t
    rw [← mul_assoc,paperSymplectic_mul_inv (uv_rawFrame_symplectic d t),one_mul]
  have hJtail (t : ℝ) (hta : a<t) : J t=F t := by
    dsimp [J]
    rw [ht t hta]
    change (d.rawFrame t)⁻¹*(d.rawFrame t*F t)=F t
    rw [← mul_assoc,paperSymplectic_inv_mul (uv_rawFrame_symplectic d t),one_mul]
  have hJnorm : Tendsto J atTop (𝓝 (1:Mat4)) := by
    apply hf.congr'
    filter_upwards [eventually_gt_atTop a] with t ht0
    exact (hJtail t ht0).symm
  have hJsym : ∀ t>0,IsPaperSymplectic (J t) := fun t ht0 =>
    paperSymplectic_mul (paperSymplectic_inverse (uv_rawFrame_symplectic d t)) (hW t ht0)
  have hJbound : ∃ b≥(0:ℝ),∀ t≥b,‖J t-1‖ ≤ C0*(d.epsOsc t+d.epsRem t) := by
    obtain ⟨b,hba,hb⟩ := hb
    refine ⟨max b (a+1),le_trans ha.le (hba.trans (le_max_left _ _)),?_⟩
    intro t ht0
    have hta : a<t := by linarith [le_max_right b (a+1)]
    rw [hJtail t hta]
    exact hb t ((le_max_left _ _).trans ht0)
  obtain ⟨C,b,hC,hb,hbound,hlim⟩ := raw_state_bound_of_normalized_tail d h hC0
    hJnorm hJsym hJbound Sigma eps hIn heps x
  simp only [restoredFlow_eq_fundamentalFlow,hrestore] at hbound hlim
  exact ⟨C,b,hC,hb,hbound,hlim⟩

/-- Original UV state/channel theorem with genuinely locally-L1 raw data:
canonical normalized tail, one global locally AC Hamiltonian solution, a.e.
ODE, all-point symplecticity, quantitative state convergence and preparation
periodicity. Auxiliary coefficient measurability and tail smallness are derived. -/
theorem uv_L1_global_state_channel {d : UVKernelData} {xMin cK : ℝ}
    (h : UVHypotheses d xMin cK)
    (hRaw : LocallyIntegrableOn d.rawGenerator (Ioi (0:ℝ)) volume)
    (hHam : ∀ᵐ t,0<t → (d.rawGenerator t).transpose*omega4+omega4*d.rawGenerator t=0) :
    ∃ W : ℝ → Mat4,
      LocallyACMatrixOnIoi W 0 ∧
      (∀ᵐ t,0<t → HasDerivAt W (d.rawGenerator t*W t) t) ∧
      (∀ t>0,IsPaperSymplectic (W t)) ∧
      Tendsto (fun t => (d.rawFrame t)⁻¹*W t) atTop (𝓝 (1:Mat4)) ∧
      (∀ x>0,(covariance4Uncertainty (symplecticVacuumCovariance (W x))).PosSemidef) ∧
      (∀ (Sigma : ℝ → Mat4) (eps : ℝ → ℝ),
        (∀ t≥xMin,‖Sigma t-(1/2:ℝ) • (1:Mat4)‖ ≤ eps t) →
        Tendsto eps atTop (𝓝 (0:ℝ)) → ∀ x>0,
        ∃ C b : ℝ,0 ≤ C ∧ 0<b ∧
          (∀ t≥b,‖fundamentalFlow W x t*Sigma t*(fundamentalFlow W x t).transpose-
            symplecticVacuumCovariance (W x)‖ ≤ C*(d.epsUV t+eps t)) ∧
          Tendsto (fun t => fundamentalFlow W x t*Sigma t*(fundamentalFlow W x t).transpose)
            atTop (𝓝 (symplecticVacuumCovariance (W x)))) ∧
      (∀ VE : Mat2,VE.PosSemidef → ∀ x>0,
        ∃ C : ℝ,0 ≤ C ∧ ∀ᶠ t in atTop,
          |flowResponse W x (periodShift d.rInf t)-flowResponse W x t|+
          |Matrix.det (flowNoise W VE x (periodShift d.rInf t))-Matrix.det (flowNoise W VE x t)| ≤
            C*d.epsUV t) ∧
      (∀ VE : Mat2,IsQuantumCovariance VE → ∀ x>0,∀ t>0,
        (msGaussianCPMatrix (systemBlock (fundamentalFlow W x t))
          (environmentBlock (fundamentalFlow W x t)) VE).PosSemidef) := by
  obtain ⟨a,ha,F,hFAC,hFae,hFsym,hFlim,hFb,hRAC,hRae,hRsym⟩ := uv_L1_tail_exists h hHam
  have ha0 := h.xMin_pos.trans ha
  have hlocal : ∀ b>0,∀ c>0,IntervalIntegrable d.rawGenerator volume b c := by
    intro b hb c hc
    apply (intervalIntegrable_iff' (by finiteness)).mpr
    exact hRaw.integrableOn_compact_subset (fun t ht => positive_of_mem_uIcc hb hc ht) isCompact_uIcc
  obtain ⟨W,hWAC,hWae,hWsym,hWtail⟩ := hamiltonian_L1_global_fundamental ha0 hlocal hHam hRAC hRae hRsym
  have hC0 : 1 ≤ uvLinearConstant cK := by
    unfold uvLinearConstant
    apply le_add_of_nonneg_right
    have hc := h.cK_nonneg
    positivity
  refine ⟨W,hWAC,hWae,hWsym,?_,?_,?_,?_,?_⟩
  · apply hFlim.congr'
    filter_upwards [eventually_gt_atTop a] with t ht
    rw [hWtail t ht]
    change F t=(d.rawFrame t)⁻¹*(d.rawFrame t*F t)
    rw [← mul_assoc,paperSymplectic_inv_mul (uv_rawFrame_symplectic d t),one_mul]
  · intro x hx
    exact symplecticVacuum_uncertainty (hWsym x hx)
  · intro Sigma eps hIn heps x _
    obtain ⟨b,hba,hbb⟩ := hFb
    exact raw_state_bound_from_global_tail h ha0 (le_trans (by norm_num) hC0) hFlim hWsym hWtail
      ⟨b,hba,fun t ht => (hbb t ht).1⟩ Sigma eps hIn heps x
  · intro VE hVE x hx
    obtain ⟨b,hba,hbb⟩ := hFb
    have hp := raw_channel_periodic_of_tail d h hC0 ⟨b,hba,fun t ht => (hbb t ht).2⟩
      hWtail hWsym VE hVE x hx
    refine ⟨8*uvLinearConstant cK*‖W x‖^2*(1+2*Matrix.det VE*(1+4*‖W x‖^2)),?_,?_⟩
    · have hv := hVE.det_nonneg
      have hc : 0 ≤ uvLinearConstant cK := le_trans (by norm_num) hC0
      positivity
    · exact hp.mono (fun _ h => h.1)
  · intro VE hVE x hx t ht
    exact ms_gaussian_cp_of_paperSymplectic
      (paperSymplectic_mul (hWsym x hx) (paperSymplectic_inverse (hWsym t ht))) hVE

end Mukanov


namespace Mukanov
open MeasureTheory Set Filter Topology
open scoped Matrix.Norms.L2Operator

lemma ac_pair_form_of_limit {F G K : ℝ → Mat4} {a : ℝ}
    (hF : LocallyACMatrixOnIoi F a) (hG : LocallyACMatrixOnIoi G a)
    (hdF : ∀ᵐ t,a<t → HasDerivAt F (K t*F t) t)
    (hdG : ∀ᵐ t,a<t → HasDerivAt G (K t*G t) t)
    (hK : ∀ᵐ t,a<t → (K t).transpose*omega4+omega4*K t=0)
    (hlim : Tendsto (fun t => (F t).transpose*omega4*G t) atTop (𝓝 omega4)) :
    ∀ x>a,(F x).transpose*omega4*G x=omega4 := by
  intro x hx
  have he : ∀ y>a,(F x).transpose*omega4*G x=(F y).transpose*omega4*G y := by
    intro y hy
    exact ac_pair_form_endpoints (hF x y hx hy) (hG x y hx hy)
      (hdF.mono (fun t h ht => h (positive_of_mem_uIcc hx hy ht)))
      (hdG.mono (fun t h ht => h (positive_of_mem_uIcc hx hy ht)))
      (hK.mono (fun t h ht => h (positive_of_mem_uIcc hx hy ht)))
  have hc : Tendsto (fun t => (F t).transpose*omega4*G t) atTop
      (𝓝 ((F x).transpose*omega4*G x)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop a] with y hy
    exact he y hy
  exact tendsto_nhds_unique hc hlim

lemma raw_pair_eq_dressed (d : UVKernelData) (W V : ℝ → Mat4) (t : ℝ) :
    (((d.rawFrame t)⁻¹*W t).transpose*omega4*((d.rawFrame t)⁻¹*V t))=
      (W t).transpose*omega4*V t := by
  rw [Matrix.transpose_mul]
  calc
    _ = (W t).transpose*((d.rawFrame t)⁻¹.transpose*omega4*(d.rawFrame t)⁻¹)*V t := by noncomm_ring
    _ = _ := by rw [paperSymplectic_transpose_form (paperSymplectic_inverse (uv_rawFrame_symplectic d t))]

/-- Uniqueness on the entire physical half-line among all locally AC raw
solutions normalized in the actual interaction frame, not only among the
particular countable-patch construction. No condition is imposed at x=0. -/
theorem uv_L1_normalized_global_unique (d : UVKernelData) {W V : ℝ → Mat4}
    (hW : LocallyACMatrixOnIoi W 0) (hV : LocallyACMatrixOnIoi V 0)
    (hdW : ∀ᵐ t,0<t → HasDerivAt W (d.rawGenerator t*W t) t)
    (hdV : ∀ᵐ t,0<t → HasDerivAt V (d.rawGenerator t*V t) t)
    (hK : ∀ᵐ t,0<t → (d.rawGenerator t).transpose*omega4+omega4*d.rawGenerator t=0)
    (htW : Tendsto (fun t => (d.rawFrame t)⁻¹*W t) atTop (𝓝 (1:Mat4)))
    (htV : Tendsto (fun t => (d.rawFrame t)⁻¹*V t) atTop (𝓝 (1:Mat4))) :
    ∀ x>0,W x=V x := by
  have hpair {U : ℝ → Mat4}
      (hu : Tendsto (fun t => (d.rawFrame t)⁻¹*U t) atTop (𝓝 (1:Mat4))) :
      Tendsto (fun t => (W t).transpose*omega4*U t) atTop (𝓝 omega4) := by
    have ht : Tendsto (fun t => ((d.rawFrame t)⁻¹*W t).transpose) atTop (𝓝 (1:Mat4)) := by
      simpa only [Function.comp_def,transpose4CLM_apply,Matrix.transpose_one] using
        (transpose4CLM.continuous.tendsto (1:Mat4)).comp htW
    have hh := (ht.mul (tendsto_const_nhds : Tendsto (fun _ : ℝ => omega4) atTop (𝓝 omega4))).mul hu
    simpa only [one_mul,mul_one,raw_pair_eq_dressed] using hh
  intro x hx
  exact symplectic_pair_cancel (ac_pair_form_of_limit hW hW hdW hdW hK (hpair htW) x hx)
    (ac_pair_form_of_limit hW hV hdW hdV hK (hpair htV) x hx)

end Mukanov

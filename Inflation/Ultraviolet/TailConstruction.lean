import Inflation.Ultraviolet.AbsolutelyContinuousFrames

set_option maxHeartbeats 800000

namespace Inflation
open MeasureTheory Set Filter Topology
open scoped Matrix.Norms.L2Operator

/-- The finite-interval definition of local L1 supplies actual measurable
representatives on the half-line. -/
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
Hamiltonian condition for its dressed coefficient, supplies the transformed one. -/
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

end Inflation

import Mukanov.Analysis.DressedFundamental
import Mukanov.Persistent.UVStateChannel

namespace Mukanov
open MeasureTheory Set Filter Topology
open scoped Matrix.Norms.L2Operator

@[simp] theorem bsRotation4_opNorm (t : ℝ) : ‖bsRotation4 t‖ = 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (bsRotation4 t)
  rw [real_conjTranspose4, bsRotation4, BS4.rotation4_orthogonal, norm_one] at h
  change 1 = ‖bsRotation4 t‖ * ‖bsRotation4 t‖ at h
  nlinarith [norm_nonneg (bsRotation4 t)]

theorem rotateKernel_opNorm_le (t : ℝ) (K : Mat4) : ‖rotateKernel t K‖ ≤ ‖K‖ := by
  unfold rotateKernel
  calc
    _ ≤ ‖bsRotation4 (-t) * K‖ * ‖bsRotation4 t‖ := norm_mul_le _ _
    _ ≤ (‖bsRotation4 (-t)‖ * ‖K‖) * ‖bsRotation4 t‖ :=
      mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ = ‖K‖ := by simp

/-- Integrability of the rotated remainder is derived by orthogonal domination. -/
theorem uv_rotated_remainder_integrable {d : UVKernelData} {xMin cK a : ℝ}
    (h : UVHypotheses d xMin cK) (ha : xMin ≤ a)
    (hm : AEStronglyMeasurable d.KremRot (volume.restrict (Ici a))) :
    IntegrableOn d.KremRot (Ici a) := by
  apply (h.remIntegrable.mono_set (Ici_subset_Ici.mpr ha)).norm.mono' hm
  filter_upwards with x
  exact rotateKernel_opNorm_le (d.theta x) (d.Krem x)

/-- No free propagator or conclusion is input to this construction. -/
theorem uv_transformed_generator_integrable {d : UVKernelData} {xMin cK a : ℝ}
    (h : UVHypotheses d xMin cK) (ha : xMin ≤ a)
    (hsmall : ∀ x ∈ Ici a, ‖d.P x‖ ≤ (1 / 2 : ℝ))
    (hr : AEStronglyMeasurable d.KremRot (volume.restrict (Ici a)))
    (hm : AEStronglyMeasurable
      (fun x => nearIdentityGenerator (d.P x) (d.KoscRot x) (d.KremRot x))
      (volume.restrict (Ici a))) :
    IntegrableOn (fun x => nearIdentityGenerator (d.P x) (d.KoscRot x) (d.KremRot x))
      (Ioi a) := by
  have hi := nearIdentity_generator_integrableOn hsmall
    (fun x hx => h.multiplierEnvelope x (ha.trans hx))
    (h.multiplierIntegrable.mono_set (Ici_subset_Ici.mpr ha))
    (uv_rotated_remainder_integrable h ha hr) hm
  exact hi.mono_set Ioi_subset_Ici_self

/-- The canonical F is explicitly (I-P) times the constructed Volterra series.
Continuity and the Hamiltonian identity are kernel conditions, not F fields. -/
theorem uv_constructed_normalized_fundamental {d : UVKernelData} {xMin cK a : ℝ}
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
    ∃ F : ℝ → Mat4, Tendsto F atTop (𝓝 (1 : Mat4)) ∧
      (∀ x ∈ Ioi a, HasDerivAt F ((d.KoscRot x + d.KremRot x) * F x) x) ∧
      (∀ x ∈ Ioi a, IsPaperSymplectic (F x)) ∧
      (∀ x ∈ Ioi a, ‖(F x)⁻¹ - 1‖ = ‖F x - 1‖) := by
  let hL := uv_transformed_generator_integrable h ha hsmall hr hm
  let F := dressedFundamental a d.P d.KoscRot d.KremRot hL
  have hdP : ∀ x ∈ Ioi a, HasDerivAt d.P (-d.KoscRot x) x := by
    intro x hx
    exact oscillatoryPrimitive_derivative_on_domain h hco (ha.trans_lt hx)
  have hsp : ∀ x ∈ Ioi a, IsPaperSymplectic (F x) :=
    dressedFundamental_symplectic a d.P d.KoscRot d.KremRot hL hcL
      (fun x (hx : x ∈ Ioi a) => hsmall x (Ioi_subset_Ici_self hx)) hdP (oscillatoryPrimitive_tendsto_zero h) hK
  refine ⟨F, dressedFundamental_tendsto a d.P d.KoscRot d.KremRot hL
    (oscillatoryPrimitive_tendsto_zero h), ?_, hsp, ?_⟩
  · intro x hx
    exact dressedFundamental_hasDerivAt a d.P d.KoscRot d.KremRot hL hcL hx
      (hsmall x (Ioi_subset_Ici_self hx)) (hdP x hx)
  · intro x hx
    exact paperSymplectic_inverse_error_norm (hsp x hx)

/-- The required smallness is obtained on a sufficiently far physical tail. -/
theorem uv_eventual_small_primitive {d : UVKernelData} {xMin cK : ℝ}
    (h : UVHypotheses d xMin cK) :
    ∃ a ≥ xMin, ∀ x ≥ a, ‖d.P x‖ ≤ (1 / 2 : ℝ) := by
  have ht := (oscillatoryPrimitive_tendsto_zero h).norm
  simp only [norm_zero] at ht
  have he : ∀ᶠ x in atTop, ‖d.P x‖ < (1 / 2 : ℝ) :=
    ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨a, ha⟩ := eventually_atTop.mp he
  refine ⟨max a xMin, le_max_right _ _, ?_⟩
  intro x hx
  exact (ha x ((le_max_left _ _).trans hx)).le

end Mukanov

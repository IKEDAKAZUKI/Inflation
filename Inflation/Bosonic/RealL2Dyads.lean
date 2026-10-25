import Inflation.Bosonic.RealL2Multipliers
import Inflation.Bosonic.RealL1Integrals
import Inflation.Bosonic.PlaneTraceIntegral

/-! Products of L2 vectors yield actual trace-class-valued L1 densities.
The Cauchy-Schwarz bound precedes every measurement output integral. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open MeasureTheory InnerProductSpace Filter Topology FockTraceClass
open scoped ENNReal ComplexOrder

section Hilbert
variable {E : Type*} [NormedAddCommGroup E] [innerE : InnerProductSpace ℂ E] [completeE : CompleteSpace E]

omit completeE in
theorem real_L2_square_integral [_completeE : CompleteSpace E] (f : RealL2 E) :
    (∫ q : ℝ, ‖f q‖^2)=‖f‖^2 := by
  have hi := Complex.ofRealCLM.integral_comp_comm
    ((memLp_two_iff_integrable_sq_norm (Lp.memLp f).1).mp (Lp.memLp f))
  change (∫ q : ℝ, ((‖f q‖^2:ℝ):ℂ))=((∫ q : ℝ, ‖f q‖^2:ℝ):ℂ) at hi
  have h := MeasureTheory.L2.inner_def (𝕜:=ℂ) f f
  simp only [inner_self_eq_norm_sq_to_K] at h
  change (‖f‖:ℂ)^2=(∫ q : ℝ, (‖f q‖:ℂ)^2) at h
  simp only [← Complex.ofReal_pow] at h
  rw [hi] at h
  exact_mod_cast h.symm

omit innerE completeE in
lemma real_L2_product_integrable [_innerE : InnerProductSpace ℂ E] [_completeE : CompleteSpace E] (f g : RealL2 E) :
    Integrable (fun q : ℝ => ‖f q‖*‖g q‖) :=
  memLp_one_iff_integrable.mp ((Lp.memLp g).norm.mul (Lp.memLp f).norm)

theorem real_L2_product_bound (f g : RealL2 E) :
    (∫ q : ℝ, ‖f q‖*‖g q‖) ≤ ‖f‖*‖g‖ := by
  have h := integral_mul_norm_le_Lp_mul_Lq
    (by rw [Real.holderConjugate_iff]; norm_num : (2:ℝ).HolderConjugate 2)
    (by simpa using Lp.memLp f) (by simpa using Lp.memLp g)
  simp only [Real.rpow_two,real_L2_square_integral] at h
  have hs (x : RealL2 E) : (‖x‖^2)^((1:ℝ)/2)=‖x‖ := by
    rw [← Real.sqrt_eq_rpow,Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg x)]
  simpa only [hs] using h

end Hilbert

lemma trace_dyad_continuous {κ : Type*} :
    Continuous (fun p : FockSpace κ × FockSpace κ => rankOneOp p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  exact rankOneOp_tendsto _ _ _ _ (continuous_fst.tendsto p) (continuous_snd.tendsto p)

lemma real_L2_dyad_integrable {κ : Type*} (f g : RealL2 (FockSpace κ)) :
    Integrable (fun q : ℝ => rankOneOp (f q) (g q)) := by
  apply (real_L2_product_integrable f g).mono'
    (trace_dyad_continuous.comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable f).prodMk (Lp.aestronglyMeasurable g)))
  filter_upwards [] with q
  simp only [rankOneOp_norm,le_refl]

def realL2Dyad {κ : Type*} (f g : RealL2 (FockSpace κ)) : RealL1 (FockTraceClass κ) :=
  (real_L2_dyad_integrable f g).toL1 (fun q => rankOneOp (f q) (g q))

lemma real_L2_dyad_ae {κ : Type*} (f g : RealL2 (FockSpace κ)) :
    (realL2Dyad f g : ℝ → FockTraceClass κ) =ᵐ[volume] fun q => rankOneOp (f q) (g q) :=
  (real_L2_dyad_integrable f g).coeFn_toL1

theorem real_L2_dyad_norm {κ : Type*} (f g : RealL2 (FockSpace κ)) :
    ‖realL2Dyad f g‖ ≤ ‖f‖*‖g‖ := by
  rw [realL2Dyad,L1.norm_of_fun_eq_integral_norm]
  simpa only [rankOneOp_norm] using real_L2_product_bound f g

/-- The weak observable pairing comes from the same fibre density and set integral. -/
theorem real_L2_dyad_pairing {κ : Type*} (f g : RealL2 (FockSpace κ))
    (B : Set ℝ) (hB : MeasurableSet B) (A : FockOperator κ) :
    boundedPairing A (realSetIntegral B (realL2Dyad f g)) =
      inner ℂ g ((realL2Projection B hB).comp (A.compLpL 2 volume) f) := by
  rw [real_set_integral_apply,← (boundedPairing A).integral_comp_comm
    (L1.integrable_coeFn (realL2Dyad f g)).integrableOn]
  rw [ContinuousLinearMap.comp_apply,real_projection_pairing]
  apply integral_congr_ae
  filter_upwards [(real_L2_dyad_ae f g).filter_mono ae_restrict_le,
    (A.coeFn_compLpL (p:=2) (μ:=volume) f).filter_mono ae_restrict_le] with q hq ha
  rw [hq,ha,trace_pairing_rank_one_image]

end Inflation.Bosonic

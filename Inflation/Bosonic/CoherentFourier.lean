import Inflation.Bosonic.CoherentL2Multiplier
import Inflation.Bosonic.Weyl

/-! Exact coherent-measurement Fourier operator in the original Weyl convention. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open MeasureTheory InnerProductSpace Filter Topology
open scoped ENNReal

def coherentPhase (a : ℂ) (p : ℝ × ℝ) : ℂ :=
  Complex.exp (a*star (planeAmplitude p)-star a*planeAmplitude p)

lemma coherent_phase_continuous (a : ℂ) : Continuous (coherentPhase a) := by
  unfold coherentPhase
  exact Complex.continuous_exp.comp
    (((plane_amplitude_continuous.star).const_mul a).sub (plane_amplitude_continuous.const_mul (star a)))

lemma coherent_phase_norm (a : ℂ) (p : ℝ × ℝ) : ‖coherentPhase a p‖ = 1 := by
  rw [coherentPhase,Complex.norm_exp]
  have he : (a*star (planeAmplitude p)-star a*planeAmplitude p).re=0 := by
    simp [Complex.star_def,Complex.mul_re]
  rw [he,Real.exp_zero]

lemma coherent_weak_pairing (m : ℝ × ℝ → ℂ)
    (hm : AEStronglyMeasurable m (volume : Measure (ℝ × ℝ)))
    (K : ℝ) (hK : ∀ p, ‖m p‖ ≤ K) (x y : FockSpace ℕ) :
    inner ℂ x (coherentWeakIntegral m hm K hK y) =
      ∫ p : ℝ × ℝ, star (coherentAnalysis x p) * (m p*coherentAnalysis y p) := by
  simp only [coherentWeakIntegral,ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right]
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coherent_multiplier_value_ae m hm K hK (coherentAnalysis y)] with p hp
  change inner ℂ (coherentAnalysis x p) (coherentMultiplierValue m hm K hK (coherentAnalysis y) p) = _
  rw [hp]
  simp [RCLike.inner_apply,mul_comm]

lemma coherent_phase_kernel_product (a w z : ℂ) (p : ℝ × ℝ) :
    star (coherentAnalysisKernel w p) * (coherentPhase a p*coherentAnalysisKernel z p) =
      (Real.pi : ℂ)⁻¹ * planeGaussian 1 (star w-star a) (z+a) 0 p := by
  rw [show star (coherentAnalysisKernel w p)*(coherentPhase a p*coherentAnalysisKernel z p) =
      (star (coherentAnalysisKernel w p)*coherentAnalysisKernel z p)*coherentPhase a p by ring,
    coherent_analysis_kernel_product]
  simp only [planeGaussian,coherentPhase,mul_assoc,← Complex.exp_add]
  congr 2
  ring

theorem coherent_phase_kernel_integral (a w z : ℂ) :
    (∫ p : ℝ × ℝ, star (coherentAnalysisKernel w p)*(coherentPhase a p*coherentAnalysisKernel z p)) =
      Complex.exp (-star a*a/2)*inner ℂ (exponentialVector w) (displacement a (exponentialVector z)) := by
  simp_rw [coherent_phase_kernel_product]
  rw [integral_const_mul,plane_gaussian_integral 1 (by norm_num),
    exponential_displacement_matrix_element]
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  simp only [Complex.ofReal_one,div_one,zero_add,← mul_assoc,inv_mul_cancel₀ hp,one_mul,
    ← Complex.exp_add]
  congr 1
  ring

lemma fock_operator_ext_exponential_pairing (A B : FockOperator ℕ)
    (h : ∀ w z : ℂ, inner ℂ (exponentialVector w) (A (exponentialVector z)) =
      inner ℂ (exponentialVector w) (B (exponentialVector z))) : A=B := by
  apply fock_operator_ext_exponential
  intro z
  apply ext_inner_left ℂ
  intro x
  refine exponential_synthesis_dense.induction_on x
    (isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)) ?_
  intro f
  simp only [exponentialSynthesis,Finsupp.linearCombination_apply,Finsupp.sum,sum_inner,inner_smul_left,h]

theorem coherent_phase_operator (a : ℂ) :
    coherentWeakIntegral (coherentPhase a) (coherent_phase_continuous a).aestronglyMeasurable
      1 (fun p => (coherent_phase_norm a p).le) =
      Complex.exp (-star a*a/2) • displacement a := by
  apply fock_operator_ext_exponential_pairing
  intro w z
  rw [coherent_weak_pairing]
  simp only [coherent_analysis_exponential,smul_apply,inner_smul_right]
  calc
    _ = ∫ p : ℝ × ℝ, star (coherentAnalysisKernel w p)*(coherentPhase a p*coherentAnalysisKernel z p) := by
      apply integral_congr_ae
      filter_upwards [coherent_kernel_L2_ae w,coherent_kernel_L2_ae z] with p hw hz
      rw [hw,hz]
    _ = _ := coherent_phase_kernel_integral a w z

theorem coherent_weyl_fourier (xi : WeylSpace) :
    coherentWeakIntegral (coherentPhase (weylAmplitude xi))
      (coherent_phase_continuous (weylAmplitude xi)).aestronglyMeasurable
      1 (fun p => (coherent_phase_norm (weylAmplitude xi) p).le) =
      Complex.exp ((-‖xi‖^2/4 : ℝ):ℂ) • weyl xi := by
  rw [coherent_phase_operator]
  have he : -star (weylAmplitude xi)*weylAmplitude xi/2 = ((-‖xi‖^2/4 : ℝ):ℂ) := by
    rw [neg_mul,weyl_amplitude_square]
    push_cast
    ring
  rw [he]
  rfl

theorem coherent_phase_quadratures (xi : WeylSpace) (p : ℝ × ℝ) :
    coherentPhase (weylAmplitude xi) p =
      Complex.exp (Complex.I*((Real.sqrt 2*(xi 0*p.1+xi 1*p.2):ℝ):ℂ)) := by
  unfold coherentPhase
  congr 1
  have hs : Real.sqrt 2 ^ 2=2 := Real.sq_sqrt (by norm_num)
  have hi : (Real.sqrt 2)⁻¹ = Real.sqrt 2/2 := by
    field_simp
    nlinarith only [hs]
  apply Complex.ext <;> simp [weylAmplitude,planeAmplitude,Complex.star_def,div_eq_mul_inv,hi] <;> ring

end Inflation.Bosonic

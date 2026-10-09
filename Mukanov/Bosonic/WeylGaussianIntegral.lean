import Mukanov.Bosonic.ComplexPlaneGaussian
import Mukanov.Bosonic.DisplacementContinuity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Constructive rank-one reconstruction from the SAME actual displacement.
The integral is taken separately in the original Hilbert space for each vector.
No operator-norm measurability or operator-norm continuity of the Weyl family is
postulated.  This avoids an invalid Bochner integral into bounded operators.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Mukanov.Bosonic
open MeasureTheory InnerProductSpace

/-- Gaussian weight selecting an arbitrary off-diagonal exponential dyad. -/
def displacementDyadWeight (z w : ℂ) : ℝ × ℝ → ℂ :=
  planeGaussian (1/2) (-star w) z (star w*z)

lemma plane_amplitude_continuous : Continuous planeAmplitude := by
  unfold planeAmplitude
  fun_prop

lemma plane_gaussian_continuous (b : ℝ) (u v d : ℂ) :
    Continuous (planeGaussian b u v d) := by
  unfold planeGaussian
  have h1 := plane_amplitude_continuous
  have h2 : Continuous (fun p : ℝ × ℝ => -(b : ℂ)*star (planeAmplitude p)*planeAmplitude p) :=
    (h1.star.const_mul (-(b : ℂ))).mul h1
  exact (((h2.add (h1.const_mul u)).add (h1.star.const_mul v)).add_const d).cexp


lemma displacement_dyad_weight_integrable (z w : ℂ) :
    Integrable (displacementDyadWeight z w) :=
  plane_gaussian_integrable (1/2) (by norm_num) _ _ _

/-- A strongly continuous, genuinely Hilbert-valued integrand. -/
def displacementDyadIntegrand (z w : ℂ) (x : FockSpace ℕ) (p : ℝ × ℝ) : FockSpace ℕ :=
  displacementDyadWeight z w p • displacement (planeAmplitude p) x

lemma displacement_dyad_integrand_integrable (z w : ℂ) (x : FockSpace ℕ) :
    Integrable (displacementDyadIntegrand z w x) := by
  have hc : Continuous (displacementDyadIntegrand z w x) :=
    (plane_gaussian_continuous (1/2) (-star w) z (star w*z)).smul
      ((displacement_strongly_continuous x).comp plane_amplitude_continuous)
  apply ((displacement_dyad_weight_integrable z w).norm.mul_const ‖x‖).mono' hc.aestronglyMeasurable
  filter_upwards [] with p
  simp only [displacementDyadIntegrand, norm_smul, displacement_norm, le_refl]

/-- Integrated absolute weight is a finite bound, not an assumed norm formula. -/
def displacementDyadBound (z w : ℂ) : ℝ := ∫ p : ℝ × ℝ, ‖displacementDyadWeight z w p‖

/-- The reconstructed bounded operator, obtained from strong-vector integration. -/
def integratedDisplacementDyad (z w : ℂ) : FockOperator ℕ :=
  ({ toFun := fun x => ∫ p : ℝ × ℝ, displacementDyadIntegrand z w x p
     map_add' := by
       intro x y
       have hfun : displacementDyadIntegrand z w (x+y) =
           fun p => displacementDyadIntegrand z w x p + displacementDyadIntegrand z w y p := by
         funext p
         simp only [displacementDyadIntegrand, map_add, smul_add]
       rw [hfun, integral_add (displacement_dyad_integrand_integrable z w x)
         (displacement_dyad_integrand_integrable z w y)]
     map_smul' := by
       intro c x
       have hfun : displacementDyadIntegrand z w (c • x) =
           fun p => c • displacementDyadIntegrand z w x p := by
         funext p
         simp only [displacementDyadIntegrand, map_smul]
         exact smul_comm _ _ _
       rw [hfun, integral_smul]
       rfl } : FockSpace ℕ →ₗ[ℂ] FockSpace ℕ).mkContinuous (displacementDyadBound z w) (by
       intro x
       calc
         _ ≤ ∫ p : ℝ × ℝ, ‖displacementDyadIntegrand z w x p‖ := norm_integral_le_integral_norm _
         _ = displacementDyadBound z w * ‖x‖ := by
           simp only [displacementDyadIntegrand, norm_smul, displacement_norm,
             integral_mul_const, displacementDyadBound])

@[simp] lemma integrated_displacement_dyad_apply (z w : ℂ) (x : FockSpace ℕ) :
    integratedDisplacementDyad z w x = ∫ p : ℝ × ℝ, displacementDyadIntegrand z w x p := rfl

/-- Actual coherent matrix coefficients in the original bra/ket convention. -/
lemma exponential_displacement_matrix_element (a b α : ℂ) :
    inner ℂ (exponentialVector a) (displacement α (exponentialVector b)) =
      Complex.exp (-star α*α/2 - star α*b + star a*(b+α)) := by
  rw [displacement_exponential]
  simp only [displacedExponential, displacementMultiplier, inner_smul_right,
    exponential_vector_inner, ← Complex.exp_add]

lemma displacement_weight_matrix_element (z w a b : ℂ) (p : ℝ × ℝ) :
    displacementDyadWeight z w p *
      inner ℂ (exponentialVector a) (displacement (planeAmplitude p) (exponentialVector b)) =
      planeGaussian 1 (star a-star w) (z-b) (star a*b+star w*z) p := by
  rw [exponential_displacement_matrix_element]
  simp only [displacementDyadWeight, planeGaussian, ← Complex.exp_add]
  congr 1
  norm_num
  ring

/-- The scalar Gaussian calculation is connected to a strong-vector integral
of the SAME Weyl representation. -/
theorem integrated_displacement_exponential_matrix (z w a b : ℂ) :
    inner ℂ (exponentialVector a) (integratedDisplacementDyad z w (exponentialVector b)) =
      (Real.pi : ℂ) * Complex.exp (star a*z+star w*b) := by
  rw [integrated_displacement_dyad_apply]
  change (innerSL ℂ (exponentialVector a))
    (∫ p : ℝ × ℝ, displacementDyadIntegrand z w (exponentialVector b) p) = _
  rw [← (innerSL ℂ (exponentialVector a)).integral_comp_comm
    (displacement_dyad_integrand_integrable z w (exponentialVector b))]
  simp only [innerSL_apply_apply, displacementDyadIntegrand, inner_smul_right,
    displacement_weight_matrix_element]
  rw [plane_gaussian_integral 1 (by norm_num)]
  have he : star a*b+star w*z+(star a-star w)*(z-b) = star a*z+star w*b := by ring
  simp only [Complex.ofReal_one, div_one, he]

/-- Exact rank-one reconstruction on the complete infinite Fock space. The
arbitrary off-diagonal amplitudes and the vacuum are included. -/
theorem integrated_displacement_dyad_eq_rankOne (z w : ℂ) :
    integratedDisplacementDyad z w =
      (Real.pi : ℂ) • rankOne ℂ (exponentialVector z) (exponentialVector w) := by
  apply fock_operator_ext_exponential
  intro b
  have hz : ∀ a, inner ℂ (exponentialVector a)
      (integratedDisplacementDyad z w (exponentialVector b) -
        ((Real.pi : ℂ) • rankOne ℂ (exponentialVector z) (exponentialVector w))
          (exponentialVector b)) = 0 := by
    intro a
    simp only [inner_sub_right, integrated_displacement_exponential_matrix,
      ContinuousLinearMap.smul_apply, rankOne_apply, inner_smul_right,
      exponential_vector_inner, Complex.exp_add]
    ring
  have hzero := eq_zero_of_inner_exponential_vector
    (integratedDisplacementDyad z w (exponentialVector b) -
      ((Real.pi : ℂ) • rankOne ℂ (exponentialVector z) (exponentialVector w))
        (exponentialVector b)) (by
      intro a
      rw [← inner_conj_symm, hz a]
      simp)
  exact sub_eq_zero.mp hzero

end Mukanov.Bosonic

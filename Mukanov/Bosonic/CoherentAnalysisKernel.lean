import Mukanov.Bosonic.WeylGaussianIntegral
import Mathlib.MeasureTheory.Function.L2Space

/-! Normalized coherent analysis on the original real coordinate plane.
The scalar Gaussian integral is established before measurement effects. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mukanov.Bosonic
open MeasureTheory InnerProductSpace
open scoped ENNReal

def coherentAnalysisKernel (z : ℂ) (p : ℝ × ℝ) : ℂ :=
  (Real.sqrt Real.pi : ℂ)⁻¹ * planeGaussian (1/2) 0 z 0 p

lemma coherent_analysis_kernel_continuous (z : ℂ) : Continuous (coherentAnalysisKernel z) :=
  (plane_gaussian_continuous (1/2) 0 z 0).const_mul _

lemma plane_gaussian_star (b : ℝ) (u v d : ℂ) (p : ℝ × ℝ) :
    star (planeGaussian b u v d p) = planeGaussian b (star v) (star u) (star d) p := by
  simp only [planeGaussian, Complex.star_def, ← Complex.exp_conj,
    map_add, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_conj]
  congr 1
  ring

lemma coherent_analysis_kernel_product (w z : ℂ) (p : ℝ × ℝ) :
    star (coherentAnalysisKernel w p) * coherentAnalysisKernel z p =
      (Real.pi : ℂ)⁻¹ * planeGaussian 1 (star w) z 0 p := by
  have hs : (Real.sqrt Real.pi : ℂ)^2 = (Real.pi : ℂ) := by
    exact_mod_cast Real.sq_sqrt Real.pi_pos.le
  simp only [coherentAnalysisKernel, star_mul, star_inv₀, plane_gaussian_star,
    star_zero, starRingEnd_apply, Complex.conj_ofReal]
  have hstar : star (Real.sqrt Real.pi : ℂ) = (Real.sqrt Real.pi : ℂ) := by simp
  rw [hstar]
  have hp : planeGaussian (1/2) (star w) 0 0 p * planeGaussian (1/2) 0 z 0 p =
      planeGaussian 1 (star w) z 0 p := by
    simp only [planeGaussian,zero_mul,zero_add,add_zero,← Complex.exp_add]
    congr 1
    push_cast
    ring
  calc
    _ = ((Real.sqrt Real.pi : ℂ)^2)⁻¹ *
        (planeGaussian (1/2) (star w) 0 0 p * planeGaussian (1/2) 0 z 0 p) := by ring
    _ = _ := by rw [hp,hs]

lemma coherent_analysis_kernel_square (z : ℂ) (p : ℝ × ℝ) :
    ‖coherentAnalysisKernel z p‖^2 =
      ((Real.pi : ℂ)⁻¹ * planeGaussian 1 (star z) z 0 p).re := by
  rw [← coherent_analysis_kernel_product]
  simp [Complex.sq_norm, Complex.normSq_apply, Complex.star_def]

theorem coherent_analysis_kernel_memLp (z : ℂ) :
    MemLp (coherentAnalysisKernel z) 2 (volume : Measure (ℝ × ℝ)) := by
  apply (memLp_two_iff_integrable_sq_norm
    (coherent_analysis_kernel_continuous z).aestronglyMeasurable).mpr
  simp_rw [coherent_analysis_kernel_square]
  exact ((plane_gaussian_integrable 1 (by norm_num) (star z) z 0).const_mul _).re

theorem coherent_analysis_kernel_gram (w z : ℂ) :
    (∫ p : ℝ × ℝ, star (coherentAnalysisKernel w p)*coherentAnalysisKernel z p) =
      inner ℂ (exponentialVector w) (exponentialVector z) := by
  simp_rw [coherent_analysis_kernel_product]
  rw [integral_const_mul, plane_gaussian_integral 1 (by norm_num)]
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  simp [exponential_vector_inner, hp]

end Mukanov.Bosonic

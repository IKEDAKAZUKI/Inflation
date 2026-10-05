import Mukanov.Bosonic.CoherentAnalysisKernel

/-! The real-line oscillator kernel, with the original Fock exponential Gram.
The normalization is pi^(-1/4) and the position coordinate has vacuum variance 1/2. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mukanov.Bosonic
open MeasureTheory InnerProductSpace
open scoped ENNReal

def positionNormalization : ℝ := (Real.sqrt (Real.sqrt Real.pi))⁻¹

def positionKernel (z : ℂ) (q : ℝ) : ℂ :=
  (positionNormalization : ℂ) *
    Complex.exp (-(q : ℂ)^2/2 + (Real.sqrt 2 : ℂ)*z*(q : ℂ) - z^2/2)

lemma position_normalization_positive : 0 < positionNormalization :=
  inv_pos.mpr (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos))

lemma position_normalization_square : positionNormalization^2 * Real.sqrt Real.pi = 1 := by
  have h : Real.sqrt (Real.sqrt Real.pi) ≠ 0 :=
    (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos)).ne'
  rw [positionNormalization,inv_pow,Real.sq_sqrt (Real.sqrt_nonneg _)]
  exact inv_mul_cancel₀ (Real.sqrt_pos.mpr Real.pi_pos).ne'

lemma position_kernel_continuous (z : ℂ) : Continuous (positionKernel z) := by
  unfold positionKernel
  fun_prop

lemma position_kernel_product (w z : ℂ) (q : ℝ) :
    star (positionKernel w q) * positionKernel z q =
      ((positionNormalization^2 : ℝ):ℂ) *
        Complex.exp (-(q : ℂ)^2 + (Real.sqrt 2 : ℂ)*(star w+z)*(q : ℂ) - ((star w)^2+z^2)/2) := by
  have hc : star (positionKernel w q)=positionKernel (star w) q := by
    have hc2 : (starRingEnd ℂ) (2:ℂ)=2 := map_ofNat (starRingEnd ℂ) 2
    simp [positionKernel,Complex.star_def,← Complex.exp_conj,hc2]
  rw [hc]
  have he : -(q:ℂ)^2+(Real.sqrt 2:ℂ)*(star w+z)*(q:ℂ)-((star w)^2+z^2)/2 =
      (-(q:ℂ)^2/2+(Real.sqrt 2:ℂ)*star w*(q:ℂ)-(star w)^2/2) +
      (-(q:ℂ)^2/2+(Real.sqrt 2:ℂ)*z*(q:ℂ)-z^2/2) := by ring
  rw [he,Complex.exp_add]
  simp only [positionKernel,Complex.ofReal_pow]
  ring

lemma position_kernel_product_integrable (w z : ℂ) :
    Integrable (fun q : ℝ => star (positionKernel w q)*positionKernel z q) := by
  simp_rw [position_kernel_product]
  have h := integrable_cexp_quadratic (b := (1:ℂ)) (by norm_num)
    ((Real.sqrt 2 : ℂ)*(star w+z)) (-((star w)^2+z^2)/2)
  simpa only [neg_mul,one_mul,sub_eq_add_neg,neg_div] using h.const_mul ((positionNormalization^2 : ℝ):ℂ)

lemma position_kernel_memLp (z : ℂ) :
    MemLp (positionKernel z) 2 (volume : Measure ℝ) := by
  apply (memLp_two_iff_integrable_sq_norm (position_kernel_continuous z).aestronglyMeasurable).mpr
  have h := (position_kernel_product_integrable z z).re
  have hs (a : ℂ) : RCLike.re (star a*a)=‖a‖^2 := by
    change (star a*a).re=‖a‖^2
    rw [Complex.sq_norm]
    simp [Complex.normSq_apply,Complex.star_def,pow_two]
  simpa only [hs] using h

/-- The real-line integral has exactly the original exponential-vector Gram. -/
theorem position_kernel_gram (w z : ℂ) :
    (∫ q : ℝ, star (positionKernel w q)*positionKernel z q) =
      inner ℂ (exponentialVector w) (exponentialVector z) := by
  simp_rw [position_kernel_product]
  rw [integral_const_mul]
  have he : (fun q : ℝ => Complex.exp (-(q:ℂ)^2 +
      (Real.sqrt 2 : ℂ)*(star w+z)*(q:ℂ) - ((star w)^2+z^2)/2)) =
      fun q : ℝ => Complex.exp (-((star w)^2+z^2)/2) *
        Complex.exp (-(1:ℂ)*(q:ℂ)^2+((Real.sqrt 2:ℂ)*(star w+z))*(q:ℂ)) := by
    funext q
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [he,integral_const_mul]
  have hg := gaussian_linear_integral 1 (by norm_num) ((Real.sqrt 2:ℂ)*(star w+z))
  simp only [Complex.ofReal_one] at hg
  rw [hg]
  have hp : ((Real.pi : ℂ)/(1:ℂ))^(1/2:ℂ)=(Real.sqrt Real.pi : ℂ) := by
    rw [div_one,Real.sqrt_eq_rpow,Complex.ofReal_cpow Real.pi_pos.le]
    norm_num
  rw [hp]
  have hs : (Real.sqrt 2 : ℂ)^2=2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have hn : ((positionNormalization^2:ℝ):ℂ)*(Real.sqrt Real.pi:ℂ)=1 := by
    exact_mod_cast position_normalization_square
  calc
    _ = (((positionNormalization^2:ℝ):ℂ)*(Real.sqrt Real.pi:ℂ)) *
        Complex.exp (-((star w)^2+z^2)/2+((Real.sqrt 2:ℂ)*(star w+z))^2/(4*(1:ℂ))) := by
      rw [Complex.exp_add]
      ring
    _ = _ := by
      rw [hn,one_mul,exponential_vector_inner]
      congr 1
      rw [mul_pow,hs]
      ring

end Mukanov.Bosonic

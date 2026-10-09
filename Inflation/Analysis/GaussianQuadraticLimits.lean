import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-! Scalar limits of bounded Gaussian characteristic factors.
The quadratic quotient is evaluated on a punctured real neighborhood, including
zero and degenerate coefficients. No unbounded-operator limit occurs here. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation
open Filter Topology

lemma real_square_punctured_tendsto :
    Tendsto (fun t : ℝ => t^2) (𝓝[≠] 0) (𝓝[≠] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,?_⟩
  · convert! ((continuous_id.pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds using 1 <;> simp
  · filter_upwards [self_mem_nhdsWithin] with t ht
    simpa using pow_ne_zero 2 (show t ≠ 0 from ht)

lemma gaussian_factor_at_zero (q : ℝ) :
    Tendsto (fun t : ℝ => Real.exp (-q*t^2/2)) (𝓝[≠] 0) (𝓝 1) := by
  have hc : Continuous (fun t : ℝ => Real.exp (-q*t^2/2)) := by fun_prop
  simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds

/-- Exact second quotient for every real q, including q=0. -/
theorem gaussian_factor_quadratic_limit (q : ℝ) :
    Tendsto (fun t : ℝ => 2*(1-Real.exp (-q*t^2/2))/t^2) (𝓝[≠] 0) (𝓝 q) := by
  have hd : HasDerivAt (fun u : ℝ => Real.exp (-q*u/2)) (-q/2) 0 := by
    convert! (((hasDerivAt_id (0 : ℝ)).const_mul (-q)).div_const 2).exp using 1 <;> simp
  have hl := (hd.tendsto_slope_zero.comp real_square_punctured_tendsto).const_mul (-2)
  convert! hl using 1
  · funext t
    simp only [Function.comp_def,zero_add,mul_zero,zero_div,Real.exp_zero,smul_eq_mul]
    simp only [div_eq_mul_inv]
    ring
  · congr 1
    ring

/-- The same bounded product separates into a transported input quotient
and the scalar noise contribution. -/
theorem gaussian_product_quadratic_limit (q b : ℝ) (f : ℝ → ℝ)
    (hf : Tendsto (fun t : ℝ => 2*(1-f t)/t^2) (𝓝[≠] 0) (𝓝 b)) :
    Tendsto (fun t : ℝ => 2*(1-Real.exp (-q*t^2/2)*f t)/t^2)
      (𝓝[≠] 0) (𝓝 (b+q)) := by
  have hl := ((gaussian_factor_at_zero q).mul hf).add (gaussian_factor_quadratic_limit q)
  convert! hl using 1
  · funext t
    simp only [div_eq_mul_inv]
    ring
  · simp

/-- First derivative of the bounded Gaussian factor vanishes at the origin. -/
lemma gaussian_factor_complex_derivative_zero (q : ℝ) :
    HasDerivAt (fun t : ℝ => Complex.exp ((-q*t^2/2 : ℝ):ℂ)) 0 0 := by
  have hd : HasDerivAt (fun t : ℝ => -q*t^2/2) 0 0 := by
    convert! (((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ))).const_mul (-q)).div_const 2 using 1 <;> simp [pow_two]
  simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd).cexp

end Inflation

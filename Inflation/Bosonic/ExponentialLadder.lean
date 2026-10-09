import Inflation.Bosonic.ExponentialDerivative

/-! Actual square-summable creation images and annihilation eigenvectors.
The coefficient identities include the vacuum and zero amplitude. They use
exact factorial recurrences and never divide by the amplitude. -/
noncomputable section
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace

lemma exponential_sqrt_factorial_succ (m : ℕ) :
    Real.sqrt ((m + 1).factorial : ℝ) =
      Real.sqrt (m + 1 : ℝ) * Real.sqrt (m.factorial : ℝ) := by
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    Real.sqrt_mul (by positivity : (0 : ℝ) ≤ m + 1)]

/-- The original photon-number lowering coefficients have an actual l2 image. -/
theorem exponential_annihilation_coefficient (z : ℂ) (m : ℕ) :
    (Real.sqrt (m + 1 : ℝ) : ℂ) * exponentialVector z (m + 1) =
      z * exponentialVector z m := by
  have hs : (Real.sqrt (m + 1 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < m + 1)).ne'
  have hf : (Real.sqrt (m.factorial : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by exact_mod_cast Nat.factorial_pos m)).ne'
  simp only [exponential_vector_apply, exponentialCoefficient,
    exponential_sqrt_factorial_succ, Complex.ofReal_mul, pow_succ]
  field_simp

@[simp] theorem exponential_derivative_zero_coefficient (z : ℂ) :
    exponentialDerivative z 0 = 0 := by
  simp [exponential_derivative_coefficient]

/-- The strong derivative is exactly the original creation coefficient sequence. -/
theorem exponential_creation_coefficient (z : ℂ) (m : ℕ) :
    exponentialDerivative z (m + 1) =
      (Real.sqrt (m + 1 : ℝ) : ℂ) * exponentialVector z m := by
  have hs : (Real.sqrt (m + 1 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < m + 1)).ne'
  have hf : (Real.sqrt (m.factorial : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by exact_mod_cast Nat.factorial_pos m)).ne'
  have hs2 : (Real.sqrt (m + 1 : ℝ) : ℂ) ^ 2 = (m : ℂ) + 1 := by
    exact_mod_cast Real.sq_sqrt (by positivity : (0 : ℝ) ≤ m + 1)
  simp only [exponential_derivative_coefficient, exponential_vector_apply,
    exponentialCoefficient, exponential_sqrt_factorial_succ, Complex.ofReal_mul,
    Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  field_simp
  linear_combination -z ^ m * hs2

/-- Inner products of the actual creation image are obtained by differentiating
an already controlled Hilbert-valued map through a continuous linear functional. -/
theorem exponential_inner_derivative (w z : ℂ) :
    inner ℂ (exponentialVector w) (exponentialDerivative z) =
      star w * Complex.exp (star w * z) := by
  have h := ((innerSL ℂ (exponentialVector w)).hasFDerivAt).comp_hasDerivAt z
    (exponential_vector_hasDerivAt z)
  have hp := ((hasDerivAt_id z).const_mul (star w)).cexp
  have h' : HasDerivAt (fun z : ℂ => Complex.exp (star w * z))
      (inner ℂ (exponentialVector w) (exponentialDerivative z)) z := by
    simpa only [Function.comp_def, innerSL_apply_apply, exponential_vector_inner] using h
  simpa [mul_comm] using h'.unique hp

/-- The conjugate identity retains the bra/ket order of the original convention. -/
theorem exponential_derivative_inner (w z : ℂ) :
    inner ℂ (exponentialDerivative w) (exponentialVector z) =
      z * Complex.exp (star w * z) := by
  rw [← inner_conj_symm, exponential_inner_derivative]
  simp [← Complex.exp_conj, Complex.star_def, mul_comm]

/-- Exact Gram kernel of the actual creation vectors. -/
theorem exponential_derivative_inner_derivative (w z : ℂ) :
    inner ℂ (exponentialDerivative w) (exponentialDerivative z) =
      (1 + star w * z) * Complex.exp (star w * z) := by
  have h := ((innerSL ℂ (exponentialDerivative w)).hasFDerivAt).comp_hasDerivAt z
    (exponential_vector_hasDerivAt z)
  have hp := (hasDerivAt_id z).mul (((hasDerivAt_id z).const_mul (star w)).cexp)
  have h' : HasDerivAt (fun z : ℂ => z * Complex.exp (star w * z))
      (inner ℂ (exponentialDerivative w) (exponentialDerivative z)) z := by
    simpa only [Function.comp_def, innerSL_apply_apply, exponential_derivative_inner] using h
  calc
    _ = 1 * Complex.exp (star w * z) + z *
        (Complex.exp (star w * z) * (star w * 1)) := h'.unique hp
    _ = _ := by ring

end Inflation.Bosonic

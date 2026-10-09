import Mukanov.Bosonic.ExponentialVectors
import Mukanov.Bosonic.PureLossIsometry

/-! Factorial-normalized action of the ORIGINAL binomial loss weights.
Both endpoints are retained: no division by sqrt(eta) is used. -/
noncomputable section
namespace Mukanov.Bosonic

lemma pure_loss_weight_factorials (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) (a l : ℕ) :
    pureLossWeight η (a+l) l * Real.sqrt (a.factorial : ℝ) * Real.sqrt (l.factorial : ℝ) =
      Real.sqrt ((a+l).factorial : ℝ) * (Real.sqrt η)^a * (Real.sqrt (1-η))^l := by
  have he : ((Real.sqrt η)^a)^2 = η^a := by
    rw [← pow_mul, Nat.mul_comm a 2, pow_mul, Real.sq_sqrt h0]
  have hr : ((Real.sqrt (1-η))^l)^2 = (1-η)^l := by
    rw [← pow_mul, Nat.mul_comm l 2, pow_mul, Real.sq_sqrt (sub_nonneg.mpr h1)]
  have hf : ((a+l).choose l : ℝ) * (a.factorial : ℝ) * (l.factorial : ℝ) =
      ((a+l).factorial : ℝ) := by
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial a l
  have hh :
      (pureLossWeight η (a+l) l * Real.sqrt (a.factorial : ℝ) * Real.sqrt (l.factorial : ℝ))^2 =
      (Real.sqrt ((a+l).factorial : ℝ) * (Real.sqrt η)^a * (Real.sqrt (1-η))^l)^2 := by
    simp only [mul_pow, pure_loss_weight_square h0 h1, Nat.add_sub_cancel,
      Real.sq_sqrt (Nat.cast_nonneg _), he, hr]
    rw [← hf]
    ring
  have hL : 0 ≤ pureLossWeight η (a+l) l * Real.sqrt (a.factorial : ℝ) *
      Real.sqrt (l.factorial : ℝ) :=
    mul_nonneg (mul_nonneg (pure_loss_weight_nonneg η (a+l) l)
      (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hR : 0 ≤ Real.sqrt ((a+l).factorial : ℝ) * (Real.sqrt η)^a *
      (Real.sqrt (1-η))^l := by positivity
  nlinarith

/-- The coefficient identity required by the same Kraus map, without changing
its weight convention or removing eta=0 or eta=1. -/
theorem pure_loss_exponential_coefficient (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1)
    (a l : ℕ) (z : ℂ) :
    (pureLossWeight η (a+l) l : ℂ) * exponentialCoefficient z (a+l) =
      exponentialCoefficient ((Real.sqrt (1-η) : ℂ) * z) l *
        exponentialCoefficient ((Real.sqrt η : ℂ) * z) a := by
  have hfac (m : ℕ) : (Real.sqrt (m.factorial : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by exact_mod_cast Nat.factorial_pos m)).ne'
  have hw : (pureLossWeight η (a+l) l : ℂ) * (Real.sqrt (a.factorial : ℝ) : ℂ) *
      (Real.sqrt (l.factorial : ℝ) : ℂ) =
      (Real.sqrt ((a+l).factorial : ℝ) : ℂ) * (Real.sqrt η : ℂ)^a *
        (Real.sqrt (1-η) : ℂ)^l := by
    exact_mod_cast pure_loss_weight_factorials η h0 h1 a l
  simp only [exponentialCoefficient, pow_add, mul_pow]
  field_simp [hfac]
  linear_combination z^a * z^l * hw

end Mukanov.Bosonic

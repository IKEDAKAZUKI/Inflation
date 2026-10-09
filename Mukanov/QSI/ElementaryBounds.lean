import Mathlib

namespace Mukanov

/-- Elementary inequality used in `eq:qsi_u2_reduction`: the arithmetic
mean of two real upper bounds never exceeds their maximum. -/
theorem average_le_max (a b : ℝ) :
    (a + b) / 2 ≤ max a b := by
  rcases le_total a b with hab | hba
  · rw [max_eq_right hab]
    linarith
  · rw [max_eq_left hba]
    linarith

/-- Squared version used for nonnegative one-time discrepancies. -/
theorem half_sum_sq_le_max_sq (a b : ℝ) :
    (a ^ 2 + b ^ 2) / 2 ≤ max (a ^ 2) (b ^ 2) := by
  exact average_le_max (a ^ 2) (b ^ 2)

end Mukanov

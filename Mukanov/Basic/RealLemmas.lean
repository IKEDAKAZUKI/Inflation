import Mathlib

namespace Mukanov

/-- For a phase-conjugating response (`τ ≤ 0`), the CP and EB scalar
thresholds coincide. -/
theorem abs_one_sub_eq_one_add_abs_of_nonpos {τ : ℝ} (hτ : τ ≤ 0) :
    |1 - τ| = 1 + |τ| := by
  rw [abs_of_nonneg]
  · rw [abs_of_nonpos hτ]
    ring
  · linarith

/-- Triangle-inequality bound used repeatedly in the one-mode channel
criteria. -/
theorem abs_one_sub_le_one_add_abs (τ : ℝ) :
    |1 - τ| ≤ 1 + |τ| := by
  calc
    |1 - τ| = |(1 : ℝ) + (-τ)| := by ring_nf
    _ ≤ |(1 : ℝ)| + |-τ| := abs_add_le _ _
    _ = 1 + |τ| := by simp

/-- The analogous bound for `|1+τ|`. -/
theorem abs_one_add_le_one_add_abs (τ : ℝ) :
    |1 + τ| ≤ 1 + |τ| := by
  calc
    |1 + τ| ≤ |(1 : ℝ)| + |τ| := abs_add_le _ _
    _ = 1 + |τ| := by simp

end Mukanov

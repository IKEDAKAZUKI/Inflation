import Mathlib

namespace Inflation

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

/-- The two CP/PPT absolute-value thresholds combine to the Gaussian EB
threshold used in the finite-energy TMSV proof. -/
theorem max_abs_one_sub_one_add (τ : ℝ) :
    max |1 - τ| |1 + τ| = 1 + |τ| := by
  apply le_antisymm
  · exact max_le (abs_one_sub_le_one_add_abs τ) (abs_one_add_le_one_add_abs τ)
  · rcases le_total 0 τ with hτ | hτ
    · have hplus : |1 + τ| = 1 + |τ| := by
        rw [abs_of_nonneg hτ, abs_of_nonneg (by linarith)]
      rw [← hplus]
      exact le_max_right _ _
    · have hminus : |1 - τ| = 1 + |τ| :=
        abs_one_sub_eq_one_add_abs_of_nonpos hτ
      rw [← hminus]
      exact le_max_left _ _

end Inflation

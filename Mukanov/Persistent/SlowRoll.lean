import Mathlib

namespace Mukanov

/-- Constant-ε scale factor coefficient `α=(1-ε)⁻¹`. -/
noncomputable def slowRollAlpha (ε : ℝ) : ℝ := (1 - ε)⁻¹

/-- Corrected resonant phase in Proposition `prop:slow_roll_period`. -/
noncomputable def slowRollTheta (ε r x0 x : ℝ) : ℝ :=
  slowRollAlpha ε * r / 2 * Real.log (x0 / x)

/-- Invariant logarithmic period for constant ε. -/
noncomputable def slowRollPeriod (ε r : ℝ) : ℝ :=
  2 * Real.pi / (slowRollAlpha ε * |r|)

/-- Equation `eq:slow_roll_resonant_phase`: the corrected period is
`(1-ε)T₀`. -/
theorem slowRollPeriod_eq
    {ε r : ℝ}
    (hε : ε < 1)
    (hr : r ≠ 0) :
    slowRollPeriod ε r = (1 - ε) * (2 * Real.pi / |r|) := by
  have h1 : 1 - ε ≠ 0 := ne_of_gt (sub_pos.mpr hε)
  have habs : |r| ≠ 0 := abs_ne_zero.mpr hr
  unfold slowRollPeriod slowRollAlpha
  field_simp
  ring

/-- Equation `eq:slow_roll_phase_difference` is an exact algebraic identity. -/
theorem slowRollTheta_sub_deSitter
    (ε r x0 x : ℝ) :
    slowRollTheta ε r x0 x - slowRollTheta 0 r x0 x =
      (slowRollAlpha ε - 1) * r / 2 * Real.log (x0 / x) := by
  unfold slowRollTheta slowRollAlpha
  norm_num
  ring

end Mukanov

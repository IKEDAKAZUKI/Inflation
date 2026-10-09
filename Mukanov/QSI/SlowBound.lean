import Mathlib

namespace Mukanov

/-- Proposition 9's exact slow-protocol one-time upper bound. -/
noncomputable def slowUpperSq (lam a b N : ℝ) : ℝ :=
  b + (a - b) * Real.exp (2 * lam * N)

/-- On any closed interval, the slow-protocol single-exponential bound is no
larger than the larger endpoint value.  This proves the analytic content
behind `eq:qsi_slow_endpoint_max` without a numerical grid. -/
theorem slowUpperSq_le_endpointMax
    {lam a b N M t : ℝ}
    (hlam : lam < 0)
    (hNM : N ≤ M)
    (htN : N ≤ t)
    (htM : t ≤ M) :
    slowUpperSq lam a b t ≤
      max (slowUpperSq lam a b N) (slowUpperSq lam a b M) := by
  by_cases hab : 0 ≤ a - b
  · have hexp : Real.exp (2 * lam * t) ≤ Real.exp (2 * lam * N) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hexp hab
    have hmono : slowUpperSq lam a b t ≤ slowUpperSq lam a b N := by
      unfold slowUpperSq
      linarith
    exact hmono.trans (le_max_left _ _)
  · have hab' : a - b ≤ 0 := le_of_not_ge hab
    have hexp : Real.exp (2 * lam * M) ≤ Real.exp (2 * lam * t) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    have hmul := mul_le_mul_of_nonpos_left hexp hab'
    have hmono : slowUpperSq lam a b t ≤ slowUpperSq lam a b M := by
      unfold slowUpperSq
      linarith
    exact hmono.trans (le_max_right _ _)

/-- Interior tolerance-crossing formula from Corollary 2. -/
noncomputable def slowAccuracyTime (lam a b eta : ℝ) : ℝ :=
  Real.log ((eta ^ 2 - b) / (a - b)) / (2 * lam)

/-- Substitution check for the analytic interior accuracy time. -/
theorem slowAccuracyTime_hits_tolerance
    {lam a b eta : ℝ}
    (hlam : lam ≠ 0)
    (hab : a ≠ b)
    (hr : 0 < (eta ^ 2 - b) / (a - b)) :
    slowUpperSq lam a b (slowAccuracyTime lam a b eta) = eta ^ 2 := by
  unfold slowUpperSq slowAccuracyTime
  have hden : 2 * lam ≠ 0 := mul_ne_zero (by norm_num) hlam
  have hsub : a - b ≠ 0 := sub_ne_zero.mpr hab
  have harg :
      2 * lam * (Real.log ((eta ^ 2 - b) / (a - b)) / (2 * lam)) =
        Real.log ((eta ^ 2 - b) / (a - b)) := by
    field_simp
  rw [harg, Real.exp_log hr]
  have hmul :
      (a - b) * ((eta ^ 2 - b) / (a - b)) = eta ^ 2 - b := by
    field_simp
  rw [hmul]
  ring

end Mukanov

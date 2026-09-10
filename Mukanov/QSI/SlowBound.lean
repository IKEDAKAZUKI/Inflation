import Mathlib

namespace Mukanov

/-- Proposition 9's exact slow-protocol one-time upper bound. -/
def slowUpperSq (λ a b N : ℝ) : ℝ :=
  b + (a - b) * Real.exp (2 * λ * N)

/-- On any closed interval, the slow-protocol single-exponential bound is no
larger than the larger endpoint value.  This proves the analytic content
behind `eq:qsi_slow_endpoint_max` without a numerical grid. -/
theorem slowUpperSq_le_endpointMax
    {λ a b N M t : ℝ}
    (hλ : λ < 0)
    (hNM : N ≤ M)
    (htN : N ≤ t)
    (htM : t ≤ M) :
    slowUpperSq λ a b t ≤
      max (slowUpperSq λ a b N) (slowUpperSq λ a b M) := by
  by_cases hab : 0 ≤ a - b
  · have hexp : Real.exp (2 * λ * t) ≤ Real.exp (2 * λ * N) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hexp hab
    have hmono : slowUpperSq λ a b t ≤ slowUpperSq λ a b N := by
      unfold slowUpperSq
      linarith
    exact hmono.trans (le_max_left _ _)
  · have hab' : a - b ≤ 0 := le_of_not_ge hab
    have hexp : Real.exp (2 * λ * M) ≤ Real.exp (2 * λ * t) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    have hmul := mul_le_mul_of_nonpos_left hexp hab'
    have hmono : slowUpperSq λ a b t ≤ slowUpperSq λ a b M := by
      unfold slowUpperSq
      linarith
    exact hmono.trans (le_max_right _ _)

/-- Interior tolerance-crossing formula from Corollary 2. -/
def slowAccuracyTime (λ a b η : ℝ) : ℝ :=
  Real.log ((η ^ 2 - b) / (a - b)) / (2 * λ)

/-- Substitution check for the analytic interior accuracy time. -/
theorem slowAccuracyTime_hits_tolerance
    {λ a b η : ℝ}
    (hλ : λ ≠ 0)
    (hab : a ≠ b)
    (hr : 0 < (η ^ 2 - b) / (a - b)) :
    slowUpperSq λ a b (slowAccuracyTime λ a b η) = η ^ 2 := by
  unfold slowUpperSq slowAccuracyTime
  have hden : 2 * λ ≠ 0 := mul_ne_zero (by norm_num) hλ
  have harg :
      2 * λ * (Real.log ((η ^ 2 - b) / (a - b)) / (2 * λ)) =
        Real.log ((η ^ 2 - b) / (a - b)) := by
    field_simp
  rw [harg, Real.exp_log hr]
  field_simp
  ring

end Mukanov

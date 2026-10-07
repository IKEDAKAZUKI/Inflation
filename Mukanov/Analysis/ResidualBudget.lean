import Mukanov.Analysis.IntegralResidual

/-! Exact composition and comparison of the residual error budget.
These scalar identities support finite-cell verification of one original
ODE trajectory. They do not replace residual or invertibility certificates. -/
noncomputable section
set_option autoImplicit false
namespace Mukanov
open Set MeasureTheory

def residualBudget (delta theta : ℝ) : ℝ := (1+delta)*Real.exp theta-1

theorem residual_budget_zero (delta : ℝ) : residualBudget delta 0=delta := by
  simp [residualBudget]

theorem residual_budget_compose (delta theta1 theta2 : ℝ) :
    residualBudget (residualBudget delta theta1) theta2=residualBudget delta (theta1+theta2) := by
  unfold residualBudget
  rw [Real.exp_add]
  ring

theorem residual_budget_nonnegative (delta theta : ℝ) (hd : 0 ≤ delta) (ht : 0 ≤ theta) :
    0 ≤ residualBudget delta theta := by
  have he : 1 ≤ Real.exp theta := Real.one_le_exp_iff.mpr ht
  unfold residualBudget
  nlinarith [mul_nonneg hd (Real.exp_nonneg theta)]

theorem residual_budget_mono (delta theta1 theta2 : ℝ) (hd : 0 ≤ delta) (ht : theta1 ≤ theta2) :
    residualBudget delta theta1 ≤ residualBudget delta theta2 :=
  sub_le_sub_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht) (by linarith)) 1

theorem residual_budget_strict_mono (delta theta1 theta2 : ℝ) (hd : 0 ≤ delta) (ht : theta1 < theta2) :
    residualBudget delta theta1 < residualBudget delta theta2 :=
  sub_lt_sub_right (mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ht) (by linarith)) 1

/-- A true constant residual envelope dominates its time-integrated bound.
This comparison concerns residual envelopes of the same approximation. -/
theorem integrated_budget_le_constant (q : ℝ → ℝ) (a b delta Q : ℝ)
    (hq : Continuous q) (hab : a ≤ b) (hd : 0 ≤ delta)
    (hQ : ∀ t ∈ Icc a b, q t ≤ Q) :
    residualBudget delta (∫ t in a..b,q t) ≤ residualBudget delta (Q*(b-a)) := by
  apply residual_budget_mono _ _ _ hd
  have h := intervalIntegral.integral_mono_on hab (hq.intervalIntegrable (μ := volume) a b)
    (continuous_const.intervalIntegrable (μ := volume) a b) hQ
  simpa only [intervalIntegral.integral_const,smul_eq_mul,mul_comm] using h

/-- Sequential cell budgets preserve the exact accumulated integral. -/
theorem residual_budget_list_compose (delta : ℝ) (cells : List ℝ) :
    cells.foldl residualBudget delta=residualBudget delta cells.sum := by
  induction cells generalizing delta with
  | nil => simp [residualBudget]
  | cons theta cells ih =>
    simp only [List.foldl_cons,List.sum_cons,ih,residual_budget_compose]

end Mukanov

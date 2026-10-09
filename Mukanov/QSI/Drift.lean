import Mukanov.Symplectic.Omega

namespace Mukanov

def qsiDrift (μ : ℝ) : Mat2 := Mat2.ofEntries 0 1 (-(μ ^ 2)) (-3)

@[simp] theorem qsiDrift_trace (μ : ℝ) : Mat2.trace (qsiDrift μ) = -3 := by
  simp [Mat2.trace, qsiDrift, Mat2.ofEntries]

theorem qsi_drift_omega_identity (μ : ℝ) :
    qsiDrift μ * Mat2.omega + Mat2.omega * Matrix.transpose (qsiDrift μ) =
      (-3 : ℝ) • Mat2.omega := by
  have ht : Matrix.transpose (qsiDrift μ) =
      Mat2.ofEntries 0 (-(μ ^ 2)) 1 (-3) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [qsiDrift, Mat2.ofEntries]
  rw [ht]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qsiDrift, Mat2.omega, Mat2.ofEntries, Matrix.mul_apply,
      Fin.sum_univ_two] <;> ring

noncomputable def qsiLambdaSlow (μ : ℝ) : ℝ := (-3 + Real.sqrt (9 - 4 * μ ^ 2)) / 2
noncomputable def qsiLambdaFast (μ : ℝ) : ℝ := (-3 - Real.sqrt (9 - 4 * μ ^ 2)) / 2

@[simp] theorem qsi_lambda_sum (μ : ℝ) :
    qsiLambdaSlow μ + qsiLambdaFast μ = -3 := by
  unfold qsiLambdaSlow qsiLambdaFast
  ring

@[simp] theorem qsi_lambda_difference (μ : ℝ) :
    qsiLambdaSlow μ - qsiLambdaFast μ = Real.sqrt (9 - 4 * μ ^ 2) := by
  unfold qsiLambdaSlow qsiLambdaFast
  ring

theorem qsi_lambdaFast_neg {μ : ℝ} (_hμ0 : 0 < μ) (_hμ : μ < (3 : ℝ) / 2) :
    qsiLambdaFast μ < 0 := by
  unfold qsiLambdaFast
  have hsqrt : 0 ≤ Real.sqrt (9 - 4 * μ ^ 2) := Real.sqrt_nonneg _
  linarith

theorem qsi_discriminant_pos {mu : ℝ} (hmu0 : 0 < mu) (hmu : mu < (3 : ℝ) / 2) :
    0 < 9 - 4 * mu ^ 2 := by
  have hp : 0 < mu * ((3 : ℝ) / 2 - mu) := mul_pos hmu0 (sub_pos.mpr hmu)
  nlinarith

end Mukanov

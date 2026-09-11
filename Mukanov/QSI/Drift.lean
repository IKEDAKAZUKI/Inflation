import Mukanov.Symplectic.Omega

namespace Mukanov

namespace Mat2

def add (A B : Mat2) : Mat2 :=
  ⟨A.a11 + B.a11, A.a12 + B.a12, A.a21 + B.a21, A.a22 + B.a22⟩

def trace (A : Mat2) : ℝ := A.a11 + A.a22

end Mat2

/-- Constant QSI drift matrix from `eq:qsi_lyapunov`. -/
def qsiDrift (μ : ℝ) : Mat2 := ⟨0, 1, -(μ ^ 2), -3⟩

@[simp] theorem qsiDrift_trace (μ : ℝ) : Mat2.trace (qsiDrift μ) = -3 := by
  simp [Mat2.trace, qsiDrift]

/-- Appendix D identity `A Ω + Ω Aᵀ = -3 Ω`. -/
theorem qsi_drift_omega_identity (μ : ℝ) :
    Mat2.add (Mat2.mul (qsiDrift μ) Mat2.omega)
      (Mat2.mul Mat2.omega (Mat2.transpose (qsiDrift μ))) =
      Mat2.smul (-3) Mat2.omega := by
  ext <;> simp [Mat2.add, Mat2.mul, Mat2.omega, Mat2.transpose,
    Mat2.smul, qsiDrift] <;> ring

/-- Slow exponent in the light-field regime. -/
noncomputable def qsiLambdaSlow (μ : ℝ) : ℝ := (-3 + Real.sqrt (9 - 4 * μ ^ 2)) / 2

/-- Fast exponent in the light-field regime. -/
noncomputable def qsiLambdaFast (μ : ℝ) : ℝ := (-3 - Real.sqrt (9 - 4 * μ ^ 2)) / 2

@[simp] theorem qsi_lambda_sum (μ : ℝ) :
    qsiLambdaSlow μ + qsiLambdaFast μ = -3 := by
  unfold qsiLambdaSlow qsiLambdaFast
  ring

@[simp] theorem qsi_lambda_difference (μ : ℝ) :
    qsiLambdaSlow μ - qsiLambdaFast μ = Real.sqrt (9 - 4 * μ ^ 2) := by
  unfold qsiLambdaSlow qsiLambdaFast
  ring

/-- In the paper's range `0 < μ < 3/2`, the fast exponent is strictly
negative. -/
theorem qsi_lambdaFast_neg {μ : ℝ} (_hμ0 : 0 < μ) (_hμ : μ < (3 : ℝ) / 2) :
    qsiLambdaFast μ < 0 := by
  unfold qsiLambdaFast
  have hsqrt : 0 ≤ Real.sqrt (9 - 4 * μ ^ 2) := Real.sqrt_nonneg _
  linarith

/-- In the same light-field range the discriminant is positive, so the slow
and fast modes are distinct. -/
theorem qsi_discriminant_pos {mu : ℝ} (hmu0 : 0 < mu) (hmu : mu < (3 : ℝ) / 2) :
    0 < 9 - 4 * mu ^ 2 := by
  have hp : 0 < mu * ((3 : ℝ) / 2 - mu) := mul_pos hmu0 (sub_pos.mpr hmu)
  nlinarith

end Mukanov

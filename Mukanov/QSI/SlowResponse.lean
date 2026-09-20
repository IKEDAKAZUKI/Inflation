import Mukanov.QSI.Relaxation

namespace Mukanov
open scoped Matrix.Norms.L2Operator

@[simp] theorem qsiEigenvalue_zero (mu : ℝ) :
    qsiEigenvalue mu 0 = qsiLambdaSlow mu := rfl
@[simp] theorem qsiEigenvalue_one (mu : ℝ) :
    qsiEigenvalue mu 1 = qsiLambdaFast mu := rfl

theorem qsi_lambda_product {mu : ℝ} (hmu : 0 < mu) (hl : mu < 3/2) :
    qsiLambdaSlow mu * qsiLambdaFast mu = mu ^ 2 := by
  have hs := (qsiGap_properties hmu hl).2.2
  unfold qsiLambdaSlow qsiLambdaFast qsiGap at *
  nlinarith

/-- Explicit inverse of the already constructed drift eigenbasis. -/
noncomputable def qsiEigenPInv (mu : ℝ) : Mat2 :=
  Mat2.ofEntries (-qsiLambdaFast mu / qsiGap mu) (1 / qsiGap mu)
    (qsiLambdaSlow mu / qsiGap mu) (-1 / qsiGap mu)

theorem qsiEigenPInv_eq {mu : ℝ} (hmu : 0 < mu) (hl : mu < 3/2) :
    (qsiEigenbasis mu)⁻¹ = qsiEigenPInv mu := by
  apply Matrix.inv_eq_right_inv
  have hg : qsiGap mu ≠ 0 := (qsiGap_properties hmu hl).1.ne'
  have hs : qsiLambdaSlow mu - qsiLambdaFast mu = qsiGap mu :=
    qsi_lambda_difference mu
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qsiEigenbasis, qsiEigenPInv, Mat2.ofEntries, Matrix.mul_apply,
      Fin.sum_univ_two] <;> field_simp [hg] <;> nlinarith

/-- The source Hamiltonian normalization: (Q,P) = S_H (z_q,z_p). -/
noncomputable def qsiHamiltonianScale (mu : ℝ) : Mat2 :=
  Mat2.ofEntries (1 / Real.sqrt mu) 0 0 (Real.sqrt mu)

/-- The exact field response is defined directly from exp(A t), not from the
fast-mode formula that will be proved below. -/
noncomputable def qsiExactResponseRow (mu t : ℝ) : Quad → ℝ :=
  fun j => Real.sqrt mu * (qsiXMatrix mu t * qsiHamiltonianScale mu) 0 j

/-- Hamiltonian-normalized rows of the two left spectral projections. -/
noncomputable def qsiSlowRow (mu : ℝ) : Quad → ℝ :=
  ![-qsiLambdaFast mu / qsiGap mu, mu / qsiGap mu]
noncomputable def qsiFastRow (mu : ℝ) : Quad → ℝ :=
  ![qsiLambdaSlow mu / qsiGap mu, -mu / qsiGap mu]
noncomputable def qsiSlowResponseRow (mu t : ℝ) : Quad → ℝ :=
  Real.exp (t * qsiLambdaSlow mu) • qsiSlowRow mu

theorem qsiExactResponseRow_entries {mu : ℝ} (hmu : 0 < mu) (t : ℝ) :
    qsiExactResponseRow mu t = ![(qsiXMatrix mu t) 0 0, mu * (qsiXMatrix mu t) 0 1] := by
  have hr : Real.sqrt mu ≠ 0 := (Real.sqrt_pos.mpr hmu).ne'
  have hs := Real.sq_sqrt hmu.le
  ext j
  fin_cases j <;>
    simp [qsiExactResponseRow, qsiHamiltonianScale, Mat2.ofEntries,
      Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp [hr] <;> simp [hs] <;> ring

/-- Exact cancellation of the slow mode in the actual matrix-exponential
response. This is the response part of manuscript eq:qsi_fast_error. -/
theorem qsi_slow_response_error_exact {mu : ℝ}
    (hmu : 0 < mu) (hl : mu < 3/2) (t : ℝ) :
    qsiExactResponseRow mu t - qsiSlowResponseRow mu t =
      Real.exp (t * qsiLambdaFast mu) • qsiFastRow mu := by
  rw [qsiExactResponseRow_entries hmu, qsiXMatrix_diagonalization hmu hl,
    qsiDiagonal_exp, qsiEigenPInv_eq hmu hl]
  have hg : qsiGap mu ≠ 0 := (qsiGap_properties hmu hl).1.ne'
  ext j
  fin_cases j <;>
    simp [qsiSlowResponseRow, qsiSlowRow, qsiFastRow, qsiEigenbasis,
      qsiEigenPInv, Mat2.ofEntries, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;>
    field_simp [hg] <;> ring

/-- In Hamiltonian coordinates the drift is [[0,mu],[-mu,-3]].  The normalized
fast row is a left eigenvector of this drift, not of the unscaled drift A. -/
def qsiNormalizedDrift (mu : ℝ) : Mat2 := Mat2.ofEntries 0 mu (-mu) (-3)

theorem qsiFastRow_left_eigen {mu : ℝ} (hmu : 0 < mu) (hl : mu < 3/2) :
    Matrix.vecMul (qsiFastRow mu) (qsiNormalizedDrift mu) =
      qsiLambdaFast mu • qsiFastRow mu := by
  have hg : qsiGap mu ≠ 0 := (qsiGap_properties hmu hl).1.ne'
  have hp := qsi_lambda_product hmu hl
  have hs := qsi_lambda_sum mu
  ext j
  fin_cases j <;>
    simp [qsiFastRow, qsiNormalizedDrift, Matrix.vecMul, dotProduct,
      Mat2.ofEntries, Fin.sum_univ_two] <;> field_simp [hg] <;> nlinarith

end Mukanov

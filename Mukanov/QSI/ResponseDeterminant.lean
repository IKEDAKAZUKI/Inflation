import Mukanov.QSI.MatrixSemigroup
import Mathlib.Analysis.SpecialFunctions.Exponential

namespace Mukanov

private theorem omega2_sq : Mat2.omega * Mat2.omega = -(1 : Mat2) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [Mat2.omega, Matrix.mul_apply, Fin.sum_univ_two]

private theorem omega2_unit : IsUnit Mat2.omega := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  norm_num [Mat2.omega, Matrix.det_fin_two]

private theorem omega2_inv : Mat2.omega⁻¹ = -Mat2.omega := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.mul_neg, omega2_sq, neg_neg]

private theorem omega2_inv_mul : Mat2.omega⁻¹ * Mat2.omega = 1 := by
  rw [omega2_inv, neg_mul, omega2_sq, neg_neg]

/-- Scalar matrices exponentiate to the actual real exponential. -/
theorem matrix2_exp_scalar (t : ℝ) :
    NormedSpace.exp (t • (1 : Mat2)) = Real.exp t • (1 : Mat2) := by
  have hd : t • (1 : Mat2) = Matrix.diagonal (fun _ : Quad => t) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hd, Matrix.exp_diagonal, Pi.exp_def]
  rw [← Real.exp_eq_exp_ℝ]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- In dimension two, the symplectic conjugate of A^T is trace(A) I - A. -/
theorem matrix2_trace_conjugate (A : Mat2) :
    A + Mat2.omega * (Matrix.transpose A) * Mat2.omega⁻¹ = Matrix.trace A • (1 : Mat2) := by
  rw [omega2_inv]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Mat2.omega, Mat2.transpose, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace, Matrix.vecMul, dotProduct, Matrix.transpose_apply] <;> ring

/-- Actual matrix exponential conformal-symplectic identity, not a separately
postulated scalar law. No spectral/discriminant restrictions are imposed. -/
theorem matrix2_exp_omega_identity (A : Mat2) :
    NormedSpace.exp A * Mat2.omega * Matrix.transpose (NormedSpace.exp A) =
      Real.exp (Matrix.trace A) • Mat2.omega := by
  let C : Mat2 := Mat2.omega * (Matrix.transpose A) * Mat2.omega⁻¹
  have hsum : A + C = Matrix.trace A • (1 : Mat2) := matrix2_trace_conjugate A
  have hc : C = Matrix.trace A • (1 : Mat2) - A := by
    calc
      C = (A + C) - A := by abel
      _ = Matrix.trace A • (1 : Mat2) - A := by rw [hsum]
  have hcomm : Commute A C := by
    change A * C = C * A
    rw [hc]
    simp [Matrix.mul_sub, Matrix.sub_mul]
  have he := Matrix.exp_add_of_commute A C hcomm
  rw [hsum, matrix2_exp_scalar] at he
  have hec : NormedSpace.exp C =
      Mat2.omega * Matrix.transpose (NormedSpace.exp A) * Mat2.omega⁻¹ := by
    dsimp [C]
    rw [Matrix.exp_conj _ _ omega2_unit]
    change Mat2.omega * NormedSpace.exp (Matrix.transpose A) * Mat2.omega⁻¹ = _
    rw [Matrix.exp_transpose]
  rw [hec] at he
  calc
    NormedSpace.exp A * Mat2.omega * Matrix.transpose (NormedSpace.exp A) =
        (NormedSpace.exp A * (Mat2.omega * Matrix.transpose (NormedSpace.exp A) * Mat2.omega⁻¹)) * Mat2.omega := by
          simp only [mul_assoc, omega2_inv_mul, mul_one]
    _ = Real.exp (Matrix.trace A) • Mat2.omega := by rw [← he]; simp

/-- Determinant of any real 2x2 matrix exponential. -/
theorem matrix2_det_exp (A : Mat2) :
    Matrix.det (NormedSpace.exp A) = Real.exp (Matrix.trace A) := by
  have h := Mat2.mul_omega_mul_transpose (NormedSpace.exp A)
  change NormedSpace.exp A * Mat2.omega * Matrix.transpose (NormedSpace.exp A) =
    Matrix.det (NormedSpace.exp A) • Mat2.omega at h
  rw [matrix2_exp_omega_identity] at h
  have he := congrArg (fun M : Mat2 => M 0 1) h
  simpa [Mat2.omega] using he.symm

/-- Manuscript QSI determinant derived from qsiXMatrix itself, for every mass
and real time, including zero mass and the repeated-eigenvalue case. -/
theorem qsiXMatrix_det (mu N : ℝ) :
    Matrix.det (qsiXMatrix mu N) = Real.exp (-3 * N) := by
  unfold qsiXMatrix
  rw [matrix2_det_exp]
  congr 1
  simp [qsiDriftMatrix, qsiDrift, Mat2.ofEntries, Matrix.trace, Fin.sum_univ_two]
  ring

theorem qsiXMatrix_det_pos (mu N : ℝ) : 0 < Matrix.det (qsiXMatrix mu N) := by
  rw [qsiXMatrix_det]
  exact Real.exp_pos _

end Mukanov

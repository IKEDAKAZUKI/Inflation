import Mukanov.Symplectic.Omega
import Mathlib.Analysis.CStarAlgebra.Matrix

namespace Mukanov
open scoped Matrix.Norms.L2Operator

@[simp] theorem omega4_transpose : Matrix.transpose omega4 = -omega4 := by
  ext i j
  rcases i with ⟨im, iq⟩; rcases j with ⟨jm, jq⟩
  fin_cases im <;> fin_cases iq <;> fin_cases jm <;> fin_cases jq <;>
    norm_num [omega4, Mat2.omega, Matrix.transpose_apply]

@[simp] theorem omega4_mul_self : omega4 * omega4 = -(1 : Mat4) := by
  ext i j
  rcases i with ⟨im, iq⟩; rcases j with ⟨jm, jq⟩
  fin_cases im <;> fin_cases iq <;> fin_cases jm <;> fin_cases jq <;>
    norm_num [omega4, Mat2.omega, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

@[simp] theorem real_conjTranspose4 (A : Mat4) : A.conjTranspose = A.transpose := by
  ext i j
  simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]

@[simp] theorem opNorm_transpose4 (A : Mat4) : ‖A.transpose‖ = ‖A‖ := by
  rw [← real_conjTranspose4 A]
  exact Matrix.l2_opNorm_conjTranspose A

@[simp] theorem opNorm_omega4 : ‖omega4‖ = 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self omega4
  rw [real_conjTranspose4, omega4_transpose, neg_mul, omega4_mul_self, neg_neg, norm_one] at h
  nlinarith [norm_nonneg omega4]

/-- Multiplication on both sides by the orthogonal symplectic form preserves
exactly the Euclidean operator norm. -/
theorem opNorm_omega4_sandwich (A : Mat4) : ‖omega4 * A * omega4‖ = ‖A‖ := by
  have bound (B : Mat4) : ‖omega4 * B * omega4‖ ≤ ‖B‖ := by
    calc
      ‖omega4 * B * omega4‖ ≤ ‖omega4 * B‖ * ‖omega4‖ := norm_mul_le _ _
      _ ≤ (‖omega4‖ * ‖B‖) * ‖omega4‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ = ‖B‖ := by simp
  have invol : omega4 * (omega4 * A * omega4) * omega4 = A := by
    calc
      _ = (omega4 * omega4) * A * (omega4 * omega4) := by noncomm_ring
      _ = A := by rw [omega4_mul_self]; simp
  exact le_antisymm (bound A) (by simpa only [invol] using bound (omega4 * A * omega4))

/-- Symplecticity supplies the inverse; no smallness assumption is used. -/
theorem paperSymplectic_inverse_formula {S : Mat4} (hS : IsPaperSymplectic S) :
    S⁻¹ = -omega4 * S.transpose * omega4 := by
  apply Matrix.inv_eq_right_inv
  calc
    S * (-omega4 * S.transpose * omega4) = -(S * omega4 * S.transpose) * omega4 := by noncomm_ring
    _ = -(omega4 * omega4) := by rw [hS]; simp
    _ = 1 := by rw [omega4_mul_self]; simp

theorem paperSymplectic_inverse_error_formula {S : Mat4} (hS : IsPaperSymplectic S) :
    S⁻¹ - 1 = -omega4 * (S.transpose - 1) * omega4 := by
  rw [paperSymplectic_inverse_formula hS]
  noncomm_ring [omega4_mul_self]

/-- Review-v7 strengthening of the manuscript inverse estimate. Valid only
for a symplectic matrix, not for arbitrary near-identity dressing factors. -/
theorem paperSymplectic_inverse_error_norm {S : Mat4} (hS : IsPaperSymplectic S) :
    ‖S⁻¹ - 1‖ = ‖S - 1‖ := by
  rw [paperSymplectic_inverse_error_formula hS]
  have hn : -omega4 * (S.transpose - 1) * omega4 = -(omega4 * (S.transpose - 1) * omega4) := by noncomm_ring
  rw [hn, norm_neg, opNorm_omega4_sandwich]
  have ht : S.transpose - 1 = (S - 1).transpose := by simp
  rw [ht, opNorm_transpose4]

theorem paperSymplectic_inverse_error_bound {S : Mat4} (hS : IsPaperSymplectic S) :
    ‖S⁻¹ - 1‖ ≤ 2 * ‖S - 1‖ := by
  rw [paperSymplectic_inverse_error_norm hS]
  nlinarith [norm_nonneg (S - 1)]

end Mukanov

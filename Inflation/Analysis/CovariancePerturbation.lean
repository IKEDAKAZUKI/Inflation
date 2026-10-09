import Inflation.Symplectic.InverseBounds

namespace Inflation
open scoped Matrix.Norms.L2Operator

/-- Congruence by W amplifies a covariance error by at most its squared
Euclidean operator norm. No positivity assumption is needed for this bound. -/
theorem covariance_congruence_norm (W E : Mat4) :
    ‖W * E * W.transpose‖ ≤ ‖W‖ ^ 2 * ‖E‖ := by
  calc
    _ ≤ ‖W * E‖ * ‖W.transpose‖ := norm_mul_le _ _
    _ ≤ (‖W‖ * ‖E‖) * ‖W.transpose‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ = ‖W‖ ^ 2 * ‖E‖ := by rw [opNorm_transpose4]; ring

/-- Vacuum covariance plus initialization error transported by a matrix near I. -/
theorem covariance_near_identity_bound (A E : Mat4) :
    ‖A * ((1 / 2 : ℝ) • (1 : Mat4) + E) * A.transpose - (1 / 2 : ℝ) • (1 : Mat4)‖ ≤
      ‖A - 1‖ + ‖A - 1‖ ^ 2 / 2 + (1 + ‖A - 1‖) ^ 2 * ‖E‖ := by
  let D : Mat4 := A - 1
  have hA : A = 1 + D := by dsimp [D]; abel
  have hDT : A.transpose = 1 + D.transpose := by rw [hA]; simp
  have alg : A * ((1 / 2 : ℝ) • (1 : Mat4) + E) * A.transpose - (1 / 2 : ℝ) • (1 : Mat4) =
      (1 / 2 : ℝ) • (D + D.transpose + D * D.transpose) + A * E * A.transpose := by
    rw [Matrix.mul_add, Matrix.add_mul]
    have hv : A * ((1 / 2 : ℝ) • (1 : Mat4)) * A.transpose =
        (1 / 2 : ℝ) • (A * A.transpose) := by simp
    rw [hv]
    have haa : A * A.transpose = 1 + (D + D.transpose + D * D.transpose) := by
      rw [hDT, hA]; noncomm_ring
    rw [haa]; module
  have hDn : ‖D + D.transpose + D * D.transpose‖ ≤ 2 * ‖D‖ + ‖D‖ ^ 2 := by
    calc
      _ ≤ ‖D + D.transpose‖ + ‖D * D.transpose‖ := norm_add_le _ _
      _ ≤ (‖D‖ + ‖D.transpose‖) + ‖D‖ * ‖D.transpose‖ := add_le_add (norm_add_le _ _) (norm_mul_le _ _)
      _ = 2 * ‖D‖ + ‖D‖ ^ 2 := by rw [opNorm_transpose4]; ring
  have hAn : ‖A‖ ≤ 1 + ‖D‖ := by calc
    ‖A‖ = ‖1 + D‖ := by rw [hA]
    _ ≤ ‖(1 : Mat4)‖ + ‖D‖ := norm_add_le _ _
    _ = 1 + ‖D‖ := by rw [norm_one]
  have hs : ‖A‖ ^ 2 ≤ (1 + ‖D‖) ^ 2 := by nlinarith [norm_nonneg A, norm_nonneg D]
  rw [alg]
  calc
    _ ≤ ‖(1 / 2 : ℝ) • (D + D.transpose + D * D.transpose)‖ + ‖A * E * A.transpose‖ := norm_add_le _ _
    _ = (1 / 2 : ℝ) * ‖D + D.transpose + D * D.transpose‖ + ‖A * E * A.transpose‖ := by rw [norm_smul]; norm_num
    _ ≤ (1 / 2 : ℝ) * (2 * ‖D‖ + ‖D‖ ^ 2) + (1 + ‖D‖) ^ 2 * ‖E‖ :=
      add_le_add (mul_le_mul_of_nonneg_left hDn (by norm_num))
        ((covariance_congruence_norm A E).trans (mul_le_mul_of_nonneg_right hs (norm_nonneg E)))
    _ = ‖A - 1‖ + ‖A - 1‖ ^ 2 / 2 + (1 + ‖A - 1‖) ^ 2 * ‖E‖ := by dsimp [D]; ring

/-- Quantitative covariance estimate for a constructed normalized fundamental
matrix. F must first be proved symplectic; its existence is not assumed proved
by this finite-dimensional estimate. -/
theorem symplectic_covariance_perturbation_bound (W F E : Mat4)
    (hF : IsPaperSymplectic F) :
    ‖W * F⁻¹ * ((1 / 2 : ℝ) • (1 : Mat4) + E) * (F⁻¹).transpose * W.transpose -
        (1 / 2 : ℝ) • (W * W.transpose)‖ ≤
      ‖W‖ ^ 2 * (‖F - 1‖ + ‖F - 1‖ ^ 2 / 2 + (1 + ‖F - 1‖) ^ 2 * ‖E‖) := by
  have alg : W * F⁻¹ * ((1 / 2 : ℝ) • (1 : Mat4) + E) * (F⁻¹).transpose * W.transpose -
      (1 / 2 : ℝ) • (W * W.transpose) =
    W * (F⁻¹ * ((1 / 2 : ℝ) • (1 : Mat4) + E) * (F⁻¹).transpose - (1 / 2 : ℝ) • (1 : Mat4)) * W.transpose := by
    simp [Matrix.mul_sub, Matrix.sub_mul, mul_assoc]
  rw [alg]
  apply (covariance_congruence_norm W _).trans
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  simpa only [paperSymplectic_inverse_error_norm hF] using covariance_near_identity_bound F⁻¹ E

theorem symplectic_covariance_linear_error_bound (W F E : Mat4)
    (hF : IsPaperSymplectic F) (hsmall : ‖F - 1‖ ≤ 1) {eps : ℝ} (hE : ‖E‖ ≤ eps) :
    ‖W * F⁻¹ * ((1 / 2 : ℝ) • (1 : Mat4) + E) * (F⁻¹).transpose * W.transpose -
        (1 / 2 : ℝ) • (W * W.transpose)‖ ≤
      ‖W‖ ^ 2 * ((3 / 2 : ℝ) * ‖F - 1‖ + 4 * eps) := by
  apply (symplectic_covariance_perturbation_bound W F E hF).trans
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have hd := norm_nonneg (F - 1)
  have he := norm_nonneg E
  have hs : (1 + ‖F - 1‖) ^ 2 ≤ 4 := by nlinarith
  have hp := mul_le_mul hs hE he (by norm_num : (0:ℝ) ≤ 4)
  nlinarith [mul_nonneg hd (sub_nonneg.mpr hsmall)]

end Inflation

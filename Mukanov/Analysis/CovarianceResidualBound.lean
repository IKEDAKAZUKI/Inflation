import Mukanov.Analysis.CovariancePerturbation

/-! A quantitative error transfer for the original covariance congruence.
The propagator error bound is explicit and does not certify numerical data by definition. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace Mukanov
open scoped Matrix.Norms.L2Operator

theorem original_covariance_error_bound (F A Sigma : Mat4) (epsilon : ℝ)
    (herror : ‖F-A‖ ≤ epsilon) :
    ‖F*Sigma*F.transpose-A*Sigma*A.transpose‖ ≤
      ‖Sigma‖*epsilon*(2*‖A‖+epsilon) := by
  have he : 0 ≤ epsilon := (norm_nonneg _).trans herror
  have hF : ‖F‖ ≤ ‖A‖+epsilon := by
    calc
      _ = ‖A+(F-A)‖ := by congr 1; abel
      _ ≤ ‖A‖+‖F-A‖ := norm_add_le _ _
      _ ≤ _ := add_le_add le_rfl herror
  have halg : F*Sigma*F.transpose-A*Sigma*A.transpose=
      (F-A)*Sigma*F.transpose+A*Sigma*(F-A).transpose := by
    rw [Matrix.transpose_sub]
    noncomm_ring
  rw [halg]
  calc
    _ ≤ ‖(F-A)*Sigma*F.transpose‖+‖A*Sigma*(F-A).transpose‖ := norm_add_le _ _
    _ ≤ (‖F-A‖*‖Sigma‖)*‖F.transpose‖+(‖A‖*‖Sigma‖)*‖(F-A).transpose‖ := by
      apply add_le_add
      · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ = (‖F-A‖*‖Sigma‖)*‖F‖+(‖A‖*‖Sigma‖)*‖F-A‖ := by rw [opNorm_transpose4,opNorm_transpose4]
    _ ≤ (epsilon*‖Sigma‖)*(‖A‖+epsilon)+(‖A‖*‖Sigma‖)*epsilon := by gcongr
    _ = _ := by ring

/-- An input covariance enclosure and a propagator enclosure stay separate. -/
theorem original_covariance_and_input_error (F A Sigma SigmaHat : Mat4) (epsilon eta : ℝ)
    (hF : ‖F-A‖ ≤ epsilon) (hSigma : ‖Sigma-SigmaHat‖ ≤ eta) :
    ‖F*Sigma*F.transpose-A*SigmaHat*A.transpose‖ ≤
      ‖Sigma‖*epsilon*(2*‖A‖+epsilon)+‖A‖^2*eta := by
  have he : F*Sigma*F.transpose-A*SigmaHat*A.transpose=
      (F*Sigma*F.transpose-A*Sigma*A.transpose)+A*(Sigma-SigmaHat)*A.transpose := by noncomm_ring
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add (original_covariance_error_bound F A Sigma epsilon hF)
    ((covariance_congruence_norm A _).trans (mul_le_mul_of_nonneg_left hSigma (sq_nonneg _))))

end Mukanov

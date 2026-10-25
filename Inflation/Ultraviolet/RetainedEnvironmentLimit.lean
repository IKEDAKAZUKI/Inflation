import Inflation.Gaussian.RetainedEnvironmentBounds
import Inflation.Ultraviolet.StateChannel

/-!
# Ultraviolet limits of the retained entropy marginal

Normalization is imposed on the same physical fundamental matrix in its
orthogonal interaction frame. Pure joint covariance and marginal uncertainty
then determine the environmental eigenvalue limit and common eventual bounds.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation
open Filter Topology Set
open scoped Matrix.Norms.L2Operator ComplexOrder

/-- Vacuum covariance error controlled in an arbitrary orthogonal frame. -/
theorem orthogonal_covariance_error_bound (Q F : Mat4) (hQ : Q.transpose * Q = 1) :
    ‖symplecticVacuumCovariance (Q * F) - (1 / 2 : ℝ) • (1 : Mat4)‖ ≤
      ‖F - 1‖ + ‖F - 1‖ ^ 2 / 2 := by
  have hQQ : Q * Q.transpose = 1 := mul_eq_one_comm.mp hQ
  have hv : Q * ((1 / 2 : ℝ) • (1 : Mat4)) * Q.transpose =
      (1 / 2 : ℝ) • (1 : Mat4) := by simp [hQQ]
  have he : symplecticVacuumCovariance (Q * F) - (1 / 2 : ℝ) • (1 : Mat4) =
      Q * (F * ((1 / 2 : ℝ) • (1 : Mat4)) * F.transpose -
        (1 / 2 : ℝ) • (1 : Mat4)) * Q.transpose := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hv]
    simp [symplecticVacuumCovariance, Matrix.transpose_mul, mul_assoc]
  rw [he]
  have h := covariance_congruence_norm Q
    (F * ((1 / 2 : ℝ) • (1 : Mat4)) * F.transpose - (1 / 2 : ℝ) • (1 : Mat4))
  rw [orthogonal4_opNorm hQ, one_pow, one_mul] at h
  exact h.trans (by simpa using covariance_near_identity_bound F (0 : Mat4))

/-- Normalization implies convergence of the full pure covariance to vacuum. -/
theorem normalized_covariance_error_tendsto (d : UVKernelData) (W : ℝ → Mat4)
    (hNorm : Tendsto (fun t => (d.rawFrame t)⁻¹ * W t) atTop (𝓝 (1 : Mat4))) :
    Tendsto (fun t => ‖symplecticVacuumCovariance (W t) -
      (1 / 2 : ℝ) • (1 : Mat4)‖) atTop (𝓝 (0 : ℝ)) := by
  let F := fun t => (d.rawFrame t)⁻¹ * W t
  have hrestore (t : ℝ) : d.rawFrame t * F t = W t := by
    dsimp [F]
    rw [← mul_assoc, paperSymplectic_mul_inv (uv_rawFrame_symplectic d t), one_mul]
  have he : Tendsto (fun t => ‖F t - 1‖) atTop (𝓝 (0 : ℝ)) := by
    simpa using (hNorm.sub_const (1 : Mat4)).norm
  have hbound : Tendsto (fun t => ‖F t - 1‖ + ‖F t - 1‖ ^ 2 / 2)
      atTop (𝓝 (0 : ℝ)) := by
    simpa using he.add ((he.pow 2).div_const 2)
  apply squeeze_zero (fun _ => norm_nonneg _) _ hbound
  intro t
  simpa only [hrestore] using
    orthogonal_covariance_error_bound (d.rawFrame t) (F t) (uv_rawFrame_orthogonal d t)

/-- The retained eigenvalue tends to the vacuum value along the same flow. -/
theorem retainedEnvironmentEigenvalue_tendsto (d : UVKernelData) (W : ℝ → Mat4)
    (hSym : ∀ t > 0, IsPaperSymplectic (W t))
    (hNorm : Tendsto (fun t => (d.rawFrame t)⁻¹ * W t) atTop (𝓝 (1 : Mat4))) :
    Tendsto (retainedEnvironmentEigenvalue W) atTop (𝓝 (1 / 2 : ℝ)) := by
  have hzero : Tendsto (fun t => retainedEnvironmentEigenvalue W t - 1 / 2)
      atTop (𝓝 (0 : ℝ)) := by
    apply squeeze_zero' _ _ (by simpa using (normalized_covariance_error_tendsto d W hNorm).pow 2)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      exact (retainedEnvironmentEigenvalue_quadratic_tail W (hSym t ht)).1
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      simpa only [one_div] using (retainedEnvironmentEigenvalue_quadratic_tail W (hSym t ht)).2
  simpa using hzero.add_const (1 / 2 : ℝ)

theorem periodShift_tendsto {r : ℝ} (hr : r ≠ 0) :
    Tendsto (periodShift r) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (max b 0)] with t ht
  exact ((le_max_left b 0).trans ht).trans
    (periodShift_ge hr ((le_max_right b 0).trans ht))

theorem retainedEnvironmentPeriodError_tendsto (d : UVKernelData) (W : ℝ → Mat4)
    (hr : d.rInf ≠ 0) (hSym : ∀ t > 0, IsPaperSymplectic (W t))
    (hNorm : Tendsto (fun t => (d.rawFrame t)⁻¹ * W t) atTop (𝓝 (1 : Mat4))) :
    Tendsto (fun t => retainedEnvironmentPeriodError W d.rInf t) atTop (𝓝 (0 : ℝ)) := by
  have h := retainedEnvironmentEigenvalue_tendsto d W hSym hNorm
  simpa [retainedEnvironmentPeriodError, Function.comp_def] using
    ((h.comp (periodShift_tendsto hr)).sub h).abs

/-- Common bounds on the original matrix and its inverse on a UV tail. -/
theorem normalized_flow_eventually_bounded (d : UVKernelData) (W : ℝ → Mat4)
    (hSym : ∀ t > 0, IsPaperSymplectic (W t))
    (hNorm : Tendsto (fun t => (d.rawFrame t)⁻¹ * W t) atTop (𝓝 (1 : Mat4))) :
    ∀ᶠ t in atTop, ‖W t‖ ≤ 2 ∧ ‖(W t)⁻¹‖ ≤ 2 := by
  let F := fun t => (d.rawFrame t)⁻¹ * W t
  have he : Tendsto (fun t => ‖F t - 1‖) atTop (𝓝 (0 : ℝ)) := by
    simpa using (hNorm.sub_const (1 : Mat4)).norm
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    he.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with t ht hsmall
  have hrestore : d.rawFrame t * F t = W t := by
    dsimp [F]
    rw [← mul_assoc, paperSymplectic_mul_inv (uv_rawFrame_symplectic d t), one_mul]
  have hW : ‖W t‖ ≤ 2 := by
    rw [← hrestore]
    calc
      _ ≤ ‖d.rawFrame t‖ * ‖F t‖ := norm_mul_le _ _
      _ = ‖F t‖ := by rw [orthogonal4_opNorm (uv_rawFrame_orthogonal d t), one_mul]
      _ ≤ 2 := norm_le_two_of_unit_error hsmall.le
  refine ⟨hW, ?_⟩
  simpa only [paperSymplectic_inverse_formula (hSym t ht), neg_mul, norm_neg,
    opNorm_omega4_sandwich, opNorm_transpose4] using hW

/-- The response determinant bound follows from the original inverse flow. -/
theorem normalized_response_eventually_bounded (d : UVKernelData) (W : ℝ → Mat4)
    (hSym : ∀ t > 0, IsPaperSymplectic (W t))
    (hNorm : Tendsto (fun t => (d.rawFrame t)⁻¹ * W t) atTop (𝓝 (1 : Mat4))) :
    ∀ᶠ t in atTop, ∀ x : ℝ, |flowResponse W x t| ≤ 4 * ‖W x‖ ^ 2 := by
  filter_upwards [normalized_flow_eventually_bounded d W hSym hNorm] with t ht
  intro x
  have hnorm : ‖systemBlock (fundamentalFlow W x t)‖ ≤ 2 * ‖W x‖ := by
    apply (systemBlock_opNorm_le _).trans
    calc
      _ ≤ ‖W x‖ * ‖(W t)⁻¹‖ := norm_mul_le _ _
      _ ≤ ‖W x‖ * 2 := mul_le_mul_of_nonneg_left ht.2 (norm_nonneg _)
      _ = _ := by ring
  have h := (abs_det_le_opNorm_sq _).trans (pow_le_pow_left₀ (norm_nonneg _) hnorm 2)
  calc
    _ ≤ (2 * ‖W x‖) ^ 2 := h
    _ = _ := by ring

end Inflation

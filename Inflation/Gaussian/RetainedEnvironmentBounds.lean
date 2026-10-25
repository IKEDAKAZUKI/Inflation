import Inflation.Gaussian.PureEnvironmentTail
import Inflation.Gaussian.ConstructedCovariance
import Inflation.Ultraviolet.ContinuousStateChannel

/-!
# Entropy marginals of pure symplectic covariances

The retained environment is the entropy principal block of the same joint
covariance. Its excess symplectic eigenvalue is quadratic in the joint
vacuum error. The noise comparison allows distinct preparation marginals.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation
open Filter Topology Set
open scoped Matrix.Norms.L2Operator ComplexOrder

/-- Entropy covariance retained from the normalized joint reference flow. -/
def retainedEnvironmentCovariance (W : ℝ → Mat4) (t : ℝ) : Mat2 :=
  block22 (symplecticVacuumCovariance (W t))

/-- The single-mode symplectic eigenvalue of the actual retained block. -/
def retainedEnvironmentEigenvalue (W : ℝ → Mat4) (t : ℝ) : ℝ :=
  environmentSymplecticEigenvalue (retainedEnvironmentCovariance W t)

/-- Added noise using the reference marginal at the preparation scale. -/
def retainedFlowNoise (W : ℝ → Mat4) (x t : ℝ) : Mat2 :=
  flowNoise W (retainedEnvironmentCovariance W t) x t

def retainedFlowNoiseAmplitude (W : ℝ → Mat4) (x t : ℝ) : ℝ :=
  Real.sqrt (Matrix.det (retainedFlowNoise W x t))

/-- Environmental change across the same logarithmic preparation period. -/
def retainedEnvironmentPeriodError (W : ℝ → Mat4) (r t : ℝ) : ℝ :=
  |retainedEnvironmentEigenvalue W (periodShift r t) - retainedEnvironmentEigenvalue W t|

theorem retainedEnvironmentCovariance_psd (W : ℝ → Mat4) (t : ℝ) :
    (retainedEnvironmentCovariance W t).PosSemidef :=
  (symplecticVacuumCovariance_psd (W t)).submatrix (fun i => (1, i))

theorem retainedEnvironmentCovariance_symm (W : ℝ → Mat4) (t : ℝ) :
    (retainedEnvironmentCovariance W t).IsSymm := by
  have h := (retainedEnvironmentCovariance_psd W t).isHermitian
  exact Matrix.isHermitian_iff_isSymm.mp h

theorem retainedEnvironmentCovariance_quantum (W : ℝ → Mat4) {t : ℝ}
    (hW : IsPaperSymplectic (W t)) :
    IsQuantumCovariance (retainedEnvironmentCovariance W t) := by
  have h := (symplecticVacuum_uncertainty hW).submatrix (fun i : Quad => (1, i))
  have he : covarianceUncertaintyMatrix (retainedEnvironmentCovariance W t) =
      (covariance4Uncertainty (symplecticVacuumCovariance (W t))).submatrix
        (fun i : Quad => (1, i)) (fun i : Quad => (1, i)) := by
    ext i j
    simp [covarianceUncertaintyMatrix, covariance4Uncertainty,
      retainedEnvironmentCovariance, block22, complexify2, complexify4, omega4]
  change (covarianceUncertaintyMatrix (retainedEnvironmentCovariance W t)).PosSemidef
  rw [he]
  exact h

theorem retainedEnvironmentEigenvalue_nonneg (W : ℝ → Mat4) (t : ℝ) :
    0 ≤ retainedEnvironmentEigenvalue W t := Real.sqrt_nonneg _

theorem retainedEnvironmentEigenvalue_ge_half (W : ℝ → Mat4) {t : ℝ}
    (hW : IsPaperSymplectic (W t)) :
    (1 / 2 : ℝ) ≤ retainedEnvironmentEigenvalue W t :=
  environment_eigenvalue_ge_half _ (retainedEnvironmentCovariance_symm W t)
    (retainedEnvironmentCovariance_quantum W hW)

/-- Reassemble every symmetric joint covariance from its original blocks. -/
theorem symmetric_joint_blocks (V : Mat4) (hV : V.IsSymm) :
    msJointCovariance (block11 V) (block12 V) (block22 V) = V := by
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases k <;> simp [msJointCovariance, fromBlocks, block11, block12, block22]
  exact hV.apply _ _

theorem retainedEnvironmentEigenvalue_quadratic_tail (W : ℝ → Mat4) {t : ℝ}
    (hW : IsPaperSymplectic (W t)) :
    0 ≤ retainedEnvironmentEigenvalue W t - 1 / 2 ∧
      retainedEnvironmentEigenvalue W t - 1 / 2 ≤
        ‖symplecticVacuumCovariance (W t) - (1 / 2 : ℝ) • (1 : Mat4)‖ ^ 2 := by
  have hs : (symplecticVacuumCovariance (W t)).IsSymm := by
    have h := (symplecticVacuumCovariance_psd (W t)).isHermitian
    exact Matrix.isHermitian_iff_isSymm.mp h
  have hb := symmetric_joint_blocks _ hs
  have hp := symplecticVacuum_purity hW
  rw [← hb] at hp
  have h := pure_environment_quadratic_tail_bound _ _ _
    (retainedEnvironmentCovariance_symm W t) (retainedEnvironmentCovariance_quantum W hW) hp
  simpa only [hb, retainedEnvironmentEigenvalue, retainedEnvironmentCovariance] using h

/-- Purity strengthens an inverse-linear joint covariance error to an
inverse-square marginal symplectic-eigenvalue error. -/
theorem retainedEnvironmentEigenvalue_inverse_square (W : ℝ → Mat4) {t K : ℝ}
    (hW : IsPaperSymplectic (W t)) (_ht : 0 < t) (_hK : 0 ≤ K)
    (hcov : ‖symplecticVacuumCovariance (W t) - (1 / 2 : ℝ) • (1 : Mat4)‖ ≤ K / t) :
    0 ≤ retainedEnvironmentEigenvalue W t - 1 / 2 ∧
      retainedEnvironmentEigenvalue W t - 1 / 2 ≤ K ^ 2 / t ^ 2 := by
  have h := retainedEnvironmentEigenvalue_quadratic_tail W hW
  refine ⟨h.1, h.2.trans ?_⟩
  rw [← div_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hcov 2

/-- Exact one-environment identity for a time-dependent retained marginal. -/
theorem retainedFlowNoiseAmplitude_identity (W : ℝ → Mat4) {x t : ℝ}
    (hx : IsPaperSymplectic (W x)) (ht : IsPaperSymplectic (W t)) :
    retainedFlowNoiseAmplitude W x t =
      retainedEnvironmentEigenvalue W t * |1 - flowResponse W x t| := by
  exact msChannelNoise_y_identity (paperSymplectic_topLeft
    (paperSymplectic_mul hx (paperSymplectic_inverse ht)))

/-- Two distinct environmental eigenvalues and two distinct responses. -/
theorem varying_environment_noise_difference {nuS nuT a b : ℝ} (hnuS : 0 ≤ nuS) :
    abs (nuS * abs (1 - b) - nuT * abs (1 - a)) ≤
      nuS * abs (b - a) + abs (1 - a) * abs (nuS - nuT) := by
  have he : nuS * abs (1 - b) - nuT * abs (1 - a) =
      (nuS * abs (1 - b) - nuS * abs (1 - a)) + (nuS - nuT) * abs (1 - a) := by ring
  rw [he]
  calc
    _ ≤ abs (nuS * abs (1 - b) - nuS * abs (1 - a)) + abs ((nuS - nuT) * abs (1 - a)) :=
      abs_add_le _ _
    _ ≤ nuS * abs (b - a) + abs ((nuS - nuT) * abs (1 - a)) :=
      add_le_add (one_environment_noise_amplitude_lipschitz (a := a) (b := b) hnuS) le_rfl
    _ = _ := by rw [abs_mul, abs_abs]; ring

/-- A joint bound for the retained-environment invariants, valid at all ranks. -/
theorem retained_environment_periodic_bound {W : ℝ → Mat4} {x s t A N C e : ℝ}
    (hx : IsPaperSymplectic (W x)) (hs : IsPaperSymplectic (W s))
    (ht : IsPaperSymplectic (W t)) (hA : |flowResponse W x t| ≤ A)
    (hN : retainedEnvironmentEigenvalue W s ≤ N)
    (hC : 0 ≤ C) (he : 0 ≤ e)
    (hresponse : |flowResponse W x s - flowResponse W x t| ≤ C * e) :
    |flowResponse W x s - flowResponse W x t| +
      |retainedFlowNoiseAmplitude W x s - retainedFlowNoiseAmplitude W x t| ≤
      ((1 + N) * C + (1 + A)) *
        (e + |retainedEnvironmentEigenvalue W s - retainedEnvironmentEigenvalue W t|) := by
  have hN0 := (retainedEnvironmentEigenvalue_nonneg W s).trans hN
  have hA0 := (abs_nonneg (flowResponse W x t)).trans hA
  rw [retainedFlowNoiseAmplitude_identity W hx hs,
    retainedFlowNoiseAmplitude_identity W hx ht]
  have hy := varying_environment_noise_difference
    (a := flowResponse W x t) (b := flowResponse W x s)
    (nuT := retainedEnvironmentEigenvalue W t) (retainedEnvironmentEigenvalue_nonneg W s)
  have hfactor : |1 - flowResponse W x t| ≤ 1 + A := by
    have h := abs_sub 1 (flowResponse W x t)
    norm_num only [abs_one] at h
    linarith
  have h1 := mul_le_mul_of_nonneg_right hN
    (abs_nonneg (flowResponse W x s - flowResponse W x t))
  have h2 := mul_le_mul_of_nonneg_right hfactor
    (abs_nonneg (retainedEnvironmentEigenvalue W s - retainedEnvironmentEigenvalue W t))
  have h3 := mul_le_mul_of_nonneg_left hresponse (show 0 ≤ 1 + N by linarith)
  have h4 := mul_nonneg (mul_nonneg (show 0 ≤ 1 + N by linarith) hC)
    (abs_nonneg (retainedEnvironmentEigenvalue W s - retainedEnvironmentEigenvalue W t))
  have h5 := mul_nonneg (show 0 ≤ 1 + A by linarith) he
  nlinarith

end Inflation

import Mukanov.Bosonic.ActualLogNegativity

/-! Exact identity, repeated-frequency, vacuum-edge and singular-noise
regressions of the original symplectic and operator constructions. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Mukanov.Bosonic
open FockTraceClass Mukanov.Sp4

theorem identity_symplectic_matrix : (1 : JointPhaseMatrix)*omega4*(1 : JointPhaseMatrix).transpose=omega4 := by simp

theorem original_identity_unitary_action (T : FockTraceClass (ℕ × ℕ)) :
    twoModePush (symplecticTwoUnitary 1 identity_symplectic_matrix) T=T := by
  calc
    _ = twoModePush (LinearIsometryEquiv.refl ℂ _) T :=
      same_symplectic_implementer_action _ _ 1 (symplectic_two_implements 1 identity_symplectic_matrix)
        implements_joint_identity T
    _ = T := two_mode_push_identity T

theorem repeated_original_symplectic_frequency (nu : ℝ) (hn : 0 < nu) :
    smallestSymplecticFrequency (pairedDiagonal nu nu)=nu ∧
      largestSymplecticFrequency (pairedDiagonal nu nu)=nu ∧
      (symplecticDelta (pairedDiagonal nu nu))^2-4*Matrix.det (pairedDiagonal nu nu)=0 := by
  have hd : (1 : JointPhaseMatrix)*pairedDiagonal nu nu*(1 : JointPhaseMatrix).transpose=pairedDiagonal nu nu := by simp
  rw [williamson_smallest_frequency _ 1 nu nu hn hn identity_symplectic_matrix hd,
    williamson_largest_frequency _ 1 nu nu hn hn identity_symplectic_matrix hd,
    williamson_original_delta _ 1 nu nu identity_symplectic_matrix hd,
    williamson_original_determinant _ 1 nu nu identity_symplectic_matrix hd]
  simp only [min_self,max_self,true_and]
  ring

theorem vacuum_edge_original_frequency :
    smallestSymplecticFrequency (pairedDiagonal (1/2) (1/2))=1/2 ∧
      largestSymplecticFrequency (pairedDiagonal (1/2) (1/2))=1/2 ∧
      (symplecticDelta (pairedDiagonal (1/2) (1/2)))^2-
        4*Matrix.det (pairedDiagonal (1/2) (1/2))=0 :=
  repeated_original_symplectic_frequency (1/2) (by norm_num)

theorem original_singular_noise_quantitative_regression (r : ℝ) (n : ℝ) (hn : 0 < n) :
    Real.log ‖(singularNoiseChannel r).sourceTMSVOutputPT n hn‖=
      max 0 (-Real.log (2*smallestSymplecticFrequency
        (referencePTCovariance (tmsvOutputCovariance (singularNoiseGaussianData r).toOneModeGaussianData n)))) :=
  actual_gaussian_source_log_negativity (singularNoiseChannel r) (singularNoiseGaussianData r)
    (singular_noise_channel_weyl r) (singular_noise_gaussian_physical r) n hn

end Mukanov.Bosonic

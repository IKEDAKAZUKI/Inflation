import Mukanov.Bosonic.SingularNoiseDilation
import Mukanov.Bosonic.SourceCovarianceGeometry
import Mukanov.Bosonic.HamiltonianRegression
import Mukanov.Bosonic.SharpBoundaryParameters

/-! Concrete original-operator regression families cover zero and rank-one
noise, rank-one response, rank-zero reset, and phase-conjugating response.
Each channel is constructed, rather than postulated from its covariance label. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder
namespace Mukanov.Bosonic
open FockTraceClass

lemma half_identity_noise_psd : ((1/2 : ℝ) • (1 : Mat2)).PosSemidef :=
  Matrix.PosSemidef.one.smul (by norm_num : (0 : ℝ) ≤ 1/2)

def rankOneBoundaryData : GaussianChannel1 where
  X := columnResponse sharpBoundaryVector
  Y := (1/2 : ℝ) • (1 : Mat2)
  y_symm := Matrix.isHermitian_iff_isSymm.mp half_identity_noise_psd.isHermitian

lemma rank_one_boundary_data_physical : rankOneBoundaryData.Physical := by
  apply GaussianChannel1.noisePSD_CPScalar_implies_physical rankOneBoundaryData half_identity_noise_psd
  norm_num [OneModeGaussianData.CPScalar,OneModeGaussianData.tau,OneModeGaussianData.y,
    rankOneBoundaryData,Mat2.det,sharp_boundary_response.1,Matrix.det_smul,Real.sqrt_div]

def vacuumResetBoundaryData : GaussianChannel1 where
  X := 0
  Y := (1/2 : ℝ) • (1 : Mat2)
  y_symm := Matrix.isHermitian_iff_isSymm.mp half_identity_noise_psd.isHermitian

lemma vacuum_reset_boundary_noise : (1/2 : ℝ) ≤ Real.sqrt (Matrix.det ((1/2 : ℝ) • (1 : Mat2))) := by
  norm_num [Matrix.det_smul,Real.sqrt_div]

def vacuumResetBoundaryChannel : FockChannel ℕ ℕ :=
  zeroResponseGaussianChannel ((1/2 : ℝ) • (1 : Mat2)) half_identity_noise_psd vacuum_reset_boundary_noise

lemma vacuum_reset_boundary_weyl :
    ActualGaussianWeylLaw vacuumResetBoundaryChannel vacuumResetBoundaryData.X vacuumResetBoundaryData.Y :=
  zero_response_gaussian_weyl _ _ _

lemma vacuum_reset_boundary_physical : vacuumResetBoundaryData.Physical := by
  apply GaussianChannel1.noisePSD_CPScalar_implies_physical vacuumResetBoundaryData half_identity_noise_psd
  norm_num [OneModeGaussianData.CPScalar,OneModeGaussianData.tau,OneModeGaussianData.y,
    vacuumResetBoundaryData,Mat2.det,Matrix.det_smul,Real.sqrt_div]

def conjugatingBoundaryResponse : Mat2 := !![-1,0;0,1]
lemma conjugating_boundary_det : Matrix.det conjugatingBoundaryResponse = -1 := by
  norm_num [conjugatingBoundaryResponse,Matrix.det_fin_two]

def conjugatingBoundaryData : GaussianChannel1 where
  X := conjugatingBoundaryResponse
  Y := 1
  y_symm := by simp

lemma conjugating_boundary_threshold :
    (1+|Matrix.det conjugatingBoundaryResponse|)/2 ≤ Real.sqrt (Matrix.det (1 : Mat2)) := by
  norm_num [conjugating_boundary_det]

def conjugatingBoundaryChannel : FockChannel ℕ ℕ :=
  invertibleGaussianMeasurePrepare conjugatingBoundaryResponse 1 Matrix.PosSemidef.one
    (by rw [conjugating_boundary_det]; norm_num) conjugating_boundary_threshold

lemma conjugating_boundary_weyl :
    ActualGaussianWeylLaw conjugatingBoundaryChannel conjugatingBoundaryData.X conjugatingBoundaryData.Y :=
  invertible_measure_prepare_weyl _ _ _ _ _

lemma conjugating_boundary_physical : conjugatingBoundaryData.Physical := by
  apply GaussianChannel1.noisePSD_CPScalar_implies_physical conjugatingBoundaryData Matrix.PosSemidef.one
  norm_num [OneModeGaussianData.CPScalar,OneModeGaussianData.tau,OneModeGaussianData.y,
    conjugatingBoundaryData,Mat2.det,conjugating_boundary_det]

/-- All five boundary types have the actual mixed-input law with derived output domain. -/
theorem actual_all_rank_boundary_moment_regression :
    HasJointMomentLaw (FockChannel.identity ℕ) 1 0 ∧
    HasJointMomentLaw sharpBoundaryChannel (columnResponse sharpBoundaryVector) ((1/2 : ℝ) • (1 : Mat2)) ∧
    HasJointMomentLaw (singularNoiseChannel 1) 1 (singularMomentumNoise 1) ∧
    HasJointMomentLaw vacuumResetBoundaryChannel 0 ((1/2 : ℝ) • (1 : Mat2)) ∧
    HasJointMomentLaw conjugatingBoundaryChannel conjugatingBoundaryResponse 1 :=
  ⟨actual_gaussian_all_rank_moment_law _ identityGaussianInputData actual_gaussian_identity identity_gaussian_input_physical,
   actual_gaussian_all_rank_moment_law _ rankOneBoundaryData sharp_boundary_exact_gaussian_parameters.1 rank_one_boundary_data_physical,
   actual_gaussian_all_rank_moment_law _ (singularNoiseGaussianData 1) (singular_noise_channel_weyl 1) (singular_noise_gaussian_physical 1),
   actual_gaussian_all_rank_moment_law _ vacuumResetBoundaryData vacuum_reset_boundary_weyl vacuum_reset_boundary_physical,
   actual_gaussian_all_rank_moment_law _ conjugatingBoundaryData conjugating_boundary_weyl conjugating_boundary_physical⟩

lemma singular_noise_channel_not_eb (r : ℝ) : ¬ (singularNoiseChannel r).IsEntanglementBreaking := by
  intro heb
  have hs := (actual_gaussian_eb_iff_scalar _ (singularNoiseGaussianData r) (singular_noise_channel_weyl r)
    (singular_noise_gaussian_physical r)).mp heb
  norm_num [OneModeGaussianData.GaussianEBScalar,OneModeGaussianData.tau,OneModeGaussianData.y,
    singularNoiseGaussianData,Mat2.det,singular_momentum_noise_det] at hs

/-- Same explicitly constructed nonzero singular-noise output is NPT, while its
real covariance and reversed real covariance are both positive definite. -/
theorem actual_nonzero_singular_noise_source_regression (n : ℝ) (hn : 0 < n) :
    Matrix.det (singularMomentumNoise 1)=0 ∧ singularMomentumNoise 1 ≠ 0 ∧
    HasFiniteFockEnergy ((singularNoiseChannel 1).sourceTMSVOutput n hn).val ∧
    HasFockCovariance ((singularNoiseChannel 1).sourceTMSVOutput n hn).val 0
      (tmsvOutputCovariance (singularNoiseGaussianData 1).toOneModeGaussianData n) ∧
    (referencePTCovariance (tmsvOutputCovariance (singularNoiseGaussianData 1).toOneModeGaussianData n)).PosDef ∧
    ¬ 0 ≤ ((singularNoiseChannel 1).sourceTMSVOutputPT n hn).val := by
  obtain ⟨he,hV⟩ := actual_gaussian_all_rank_source_moments _ (singularNoiseGaussianData 1)
    (singular_noise_channel_weyl 1) (singular_noise_gaussian_physical 1) n hn
  refine ⟨singular_momentum_noise_det 1,singular_momentum_noise_nonzero 1 (by norm_num),he,hV,
    (actual_gaussian_source_covariance_positive _ (singularNoiseGaussianData 1)
      (singular_noise_channel_weyl 1) (singular_noise_gaussian_physical 1) n hn).2,?_⟩
  intro hp
  exact singular_noise_channel_not_eb 1
    ((actual_gaussian_source_pt_positive_iff_eb _ (singularNoiseGaussianData 1)
      (singular_noise_channel_weyl 1) (singular_noise_gaussian_physical 1) n hn).mp hp)

end Mukanov.Bosonic

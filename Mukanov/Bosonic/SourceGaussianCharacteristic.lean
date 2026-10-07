import Mukanov.Bosonic.TwoModeGaussianStates
import Mukanov.Bosonic.AllRankGaussianMoments
import Mukanov.Bosonic.PartialTransposeCharacteristic

/-! The actual source and its actual channel output have exactly the original
covariance characteristic. The source identification uses its constructed
squeezing unitary and uniqueness of already proved intrinsic moments. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mukanov.Bosonic
open FockTraceClass

 theorem density_eq_of_operator_eq {ι : Type*} (rho sigma : FockDensity ι)
    (h : rho.operator=sigma.operator) : rho=sigma := by
  cases rho
  cases sigma
  cases h
  rfl

 theorem source_tmsv_is_actual_squeezed_vacuum (n : ℝ) (hn : 0 < n) :
    gaussianReferenceDensity (twoModeSqueezing (tmsvParameter n)
      (tmsv_parameter_range hn).1.le (tmsv_parameter_range hn).2)=sourceTMSV n hn := by
  apply density_eq_of_operator_eq
  rw [reference_density_rank_one,two_mode_squeezing_vacuum]
  rfl

/-- The exact matrix in the manuscript belongs to the actual source density. -/
 theorem source_squeezing_original_covariance (n : ℝ) (hn : 0 < n) :
    symplecticVacuumCovariance (squeezingSymplectic (tmsvParameter n))=tmsvCovariance n := by
  have hm := implemented_reference_moments _ _
    (implements_joint_squeezing (tmsvParameter n) (tmsv_parameter_range hn).1.le (tmsv_parameter_range hn).2)
  rw [source_tmsv_is_actual_squeezed_vacuum n hn] at hm
  exact (mixed_fock_moments_unique hm.2
    (pure_fock_covariance_is_mixed (source_tmsv_operator_covariance hn))).2

 theorem source_tmsv_directional_characteristic (n : ℝ) (hn : 0 < n)
    (a : JointQuadratureDirection) :
    densityWeylCharacteristic (sourceTMSV n hn) a=
      Complex.exp ((-jointQuadraticForm (tmsvCovariance n) a/2 : ℝ):ℂ) := by
  have hw := implemented_reference_characteristic _ _
    (implements_joint_squeezing (tmsvParameter n) (tmsv_parameter_range hn).1.le (tmsv_parameter_range hn).2) a
  rw [source_tmsv_is_actual_squeezed_vacuum n hn,source_squeezing_original_covariance n hn] at hw
  exact hw

 theorem actual_gaussian_output_directional_characteristic (C : FockChannel ℕ ℕ)
    (Phi : OneModeGaussianData) (hC : ActualGaussianWeylLaw C Phi.X Phi.Y)
    (n : ℝ) (hn : 0 < n) (a : JointQuadratureDirection) :
    densityWeylCharacteristic (channelOutputDensity C (sourceTMSV n hn)) a=
      Complex.exp ((-jointQuadraticForm (tmsvOutputCovariance Phi n) a/2 : ℝ):ℂ) := by
  rw [actual_gaussian_joint_density_weyl C Phi.X Phi.Y hC,
    source_tmsv_directional_characteristic n hn,← Complex.exp_add]
  rw [← channel_moment_covariance_original_source Phi n,channelMomentCovariance,
    joint_quadratic_form_add_matrix,joint_quadratic_form_congruence]
  congr 1
  push_cast
  ring

 theorem reference_flip_mode_zero (a : JointQuadratureDirection) :
    modeWeylDirection (jointWeylPullback referenceMomentumFlip a) 0=modeWeylDirection a 0 := by
  ext j
  fin_cases j <;> simp [modeWeylDirection,jointWeylPullback,referenceMomentumFlip,
    referenceMomentumSign,Fintype.sum_prod_type,Fin.sum_univ_two]

 theorem reference_flip_mode_one (a : JointQuadratureDirection) :
    modeWeylDirection (jointWeylPullback referenceMomentumFlip a) 1=
      referenceTransposeParameter (modeWeylDirection a 1) := by
  ext j
  fin_cases j <;> simp [modeWeylDirection,jointWeylPullback,referenceMomentumFlip,
    referenceMomentumSign,referenceTransposeParameter,Fintype.sum_prod_type,Fin.sum_univ_two]

/-- The original matrix transpose relation on two separately trace-class operators. -/
 theorem actual_reference_pt_directional_characteristic (rho T : FockTraceClass (ℕ × ℕ))
    (hPT : HasReferencePartialTranspose rho.val T.val) (a : JointQuadratureDirection) :
    boundedPairing (jointWeyl a) T=
      boundedPairing (jointWeyl (jointWeylPullback referenceMomentumFlip a)) rho := by
  rw [joint_weyl_mode_pair,joint_weyl_mode_pair,reference_flip_mode_zero,reference_flip_mode_one]
  exact reference_pt_joint_weyl_characteristic rho T hPT _ _

/-- Exact Gaussian characteristic of the same actual source-output partial transpose. -/
 theorem actual_gaussian_pt_original_covariance_characteristic (C : FockChannel ℕ ℕ)
    (Phi : OneModeGaussianData) (hC : ActualGaussianWeylLaw C Phi.X Phi.Y)
    (n : ℝ) (hn : 0 < n) (a : JointQuadratureDirection) :
    boundedPairing (jointWeyl a) (C.sourceTMSVOutputPT n hn)=
      Complex.exp ((-jointQuadraticForm (referencePTCovariance (tmsvOutputCovariance Phi n)) a/2 : ℝ):ℂ) := by
  rw [actual_reference_pt_directional_characteristic _ _ (C.source_tmsv_output_pt_domain n hn).2.1]
  change densityWeylCharacteristic (channelOutputDensity C (sourceTMSV n hn))
    (jointWeylPullback referenceMomentumFlip a)=_
  rw [actual_gaussian_output_directional_characteristic C Phi hC n hn,
    reference_pt_covariance_matrix,joint_quadratic_form_congruence]

end Mukanov.Bosonic

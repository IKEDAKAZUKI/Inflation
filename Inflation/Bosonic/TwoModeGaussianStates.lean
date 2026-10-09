import Inflation.Bosonic.TwoModeUnitaryTransport
import Inflation.Gaussian.ConstructedCovariance

/-! Actual pure Gaussian densities and intrinsic moments from bounded Weyl laws.
The covariance belongs to the original number-basis density operator. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open FockTraceClass InnerProductSpace

 theorem joint_weyl_mode_pair (a : JointQuadratureDirection) :
    jointWeyl a=fockTensorOperator (weyl (modeWeylDirection a 0)) (weyl (modeWeylDirection a 1)) := rfl

 theorem vacuum_direction_form (a : JointQuadratureDirection) :
    jointQuadraticForm ((1/2 : ℝ) • (1 : JointPhaseMatrix)) a=
      (‖modeWeylDirection a 0‖^2+‖modeWeylDirection a 1‖^2)/2 := by
  simp [jointQuadraticForm,EuclideanSpace.real_norm_sq_eq,modeWeylDirection,
    Fintype.sum_prod_type,Fin.sum_univ_two]
  ring

 theorem joint_number_vacuum_characteristic (a : JointQuadratureDirection) :
    densityWeylCharacteristic jointNumberVacuum a=
      Complex.exp ((-jointQuadraticForm ((1/2 : ℝ) • (1 : JointPhaseMatrix)) a/2 : ℝ):ℂ) := by
  rw [densityWeylCharacteristic,joint_weyl_mode_pair,joint_number_vacuum_right_product]
  change boundedPairing _ (rightCrossProduct (ket (0:ℕ)) (ket (0:ℕ)) numberVacuum)=_
  rw [tensor_pairing_cross_product,weyl_vacuum_expectation,← actual_weyl_characteristic_pairing]
  change Complex.exp _ * fockTrace (numberVacuum.val*weyl (modeWeylDirection a 0))=_
  rw [number_vacuum_weyl,← Complex.exp_add,vacuum_direction_form]
  congr 1
  push_cast
  ring

/-- Finite energy and all intrinsic moments follow from the density's own
Gaussian characteristic. No unbounded output moment is assumed. -/
 theorem centered_gaussian_density_moments (rho : FockDensity (ℕ × ℕ)) (V : JointPhaseMatrix)
    (hV : ∀ i j, V i j=V j i)
    (hW : ∀ a : JointQuadratureDirection, densityWeylCharacteristic rho a=
      Complex.exp ((-jointQuadraticForm V a/2 : ℝ):ℂ)) :
    HasFiniteFockEnergy rho.operator ∧ HasFockCovariance rho.operator 0 V := by
  have ht (a : JointQuadratureDirection) : densityWeylCharacteristic rho a=
      Complex.exp ((-jointQuadraticForm V a/2 : ℝ):ℂ)*
        densityWeylCharacteristic jointNumberVacuum (jointWeylPullback 0 a) := by
    have hz : jointWeylPullback (0 : JointPhaseMatrix) a=0 := by
      funext j
      simp [jointWeylPullback]
    simpa only [hz,density_weyl_characteristic_zero,mul_one] using hW a
  simpa [jointTransportedCovariance] using gaussian_weyl_transport_actual_moments
    jointNumberVacuum rho joint_number_vacuum_energy 0 V hV ht

 def gaussianReferenceDensity (U : JointFockUnitary) : FockDensity (ℕ × ℕ) :=
  isometryPushDensity U.toLinearIsometry jointNumberVacuum

 theorem implemented_reference_characteristic (U : JointFockUnitary) (S : JointPhaseMatrix)
    (hU : ImplementsJoint U S) (a : JointQuadratureDirection) :
    densityWeylCharacteristic (gaussianReferenceDensity U) a=
      Complex.exp ((-jointQuadraticForm (symplecticVacuumCovariance S) a/2 : ℝ):ℂ) := by
  rw [gaussianReferenceDensity,implemented_density_weyl U S hU,joint_number_vacuum_characteristic,
    ← joint_quadratic_form_congruence]
  congr 2
  simp [symplecticVacuumCovariance,Matrix.mul_smul,Matrix.smul_mul]

 theorem implemented_reference_moments (U : JointFockUnitary) (S : JointPhaseMatrix)
    (hU : ImplementsJoint U S) :
    HasFiniteFockEnergy (gaussianReferenceDensity U).operator ∧
      HasFockCovariance (gaussianReferenceDensity U).operator 0 (symplecticVacuumCovariance S) := by
  apply centered_gaussian_density_moments
  · intro i j
    have h := (symplecticVacuumCovariance_psd S).isHermitian
    have hs := Matrix.isHermitian_iff_isSymm.mp h
    exact (hs.apply i j).symm
  · exact implemented_reference_characteristic U S hU

/-- The original vacuum ket is sent by the actual Hilbert unitary. -/
 theorem reference_density_rank_one (U : JointFockUnitary) :
    (gaussianReferenceDensity U).operator=
      rankOne ℂ (U (ket (0,0))) (U (ket (0,0))) := by
  change (twoModePush U (rankOneOp (ket (0,0)) (ket (0,0)))).val=_
  rw [twoModePush,isometryPush_rankOne]
  rfl

 theorem reference_density_unit_vector (U : JointFockUnitary) : ‖U (ket (0,0))‖=1 := by
  rw [U.norm_map,ket_norm]

 def symplecticReferenceDensity (S : JointPhaseMatrix) (hS : S*omega4*S.transpose=omega4) :
    FockDensity (ℕ × ℕ) := gaussianReferenceDensity (symplecticTwoUnitary S hS)

 theorem symplectic_reference_moments (S : JointPhaseMatrix) (hS : S*omega4*S.transpose=omega4) :
    HasFiniteFockEnergy (symplecticReferenceDensity S hS).operator ∧
      HasFockCovariance (symplecticReferenceDensity S hS).operator 0 (symplecticVacuumCovariance S) :=
  implemented_reference_moments _ S (symplectic_two_implements S hS)

end Inflation.Bosonic

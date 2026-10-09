import Mukanov.Bosonic.SymplecticTwoMode
import Mukanov.Bosonic.SingularNoiseDilation
import Mukanov.Bosonic.IntrinsicWeylMoments
import Mukanov.Bosonic.UnitaryChannels

/-! Actual trace-class transport by the constructed two-mode Hilbert unitaries.
Pointwise phase choices disappear from conjugation by characteristic uniqueness. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mukanov.Bosonic
open FockTraceClass InnerProductSpace

 def twoModePush (U : JointFockUnitary) :
    FockTraceClass (ℕ × ℕ) →L[ℂ] FockTraceClass (ℕ × ℕ) := isometryPush U.toLinearIsometry

 theorem two_mode_push_comp (U V : JointFockUnitary) (T : FockTraceClass (ℕ × ℕ)) :
    twoModePush U (twoModePush V T)=twoModePush (V.trans U) T := by
  have he : (twoModePush U).comp (twoModePush V)=twoModePush (V.trans U) := by
    apply trace_map_ext_matrix_units
    intro i j
    simp only [twoModePush,ContinuousLinearMap.comp_apply,isometryPush_rankOne,
      LinearIsometryEquiv.coe_toLinearIsometry,LinearIsometryEquiv.trans_apply]
  exact congrArg (fun F : FockTraceClass (ℕ × ℕ) →L[ℂ] FockTraceClass (ℕ × ℕ) => F T) he

 theorem two_mode_push_identity (T : FockTraceClass (ℕ × ℕ)) :
    twoModePush (LinearIsometryEquiv.refl ℂ _) T=T := by
  have he : twoModePush (LinearIsometryEquiv.refl ℂ _)=ContinuousLinearMap.id ℂ (FockTraceClass (ℕ × ℕ)) := by
    apply trace_map_ext_matrix_units
    intro i j
    simp only [twoModePush,isometryPush_rankOne,LinearIsometryEquiv.coe_toLinearIsometry,
      ContinuousLinearMap.id_apply]
    rfl
  exact congrArg (fun F : FockTraceClass (ℕ × ℕ) →L[ℂ] FockTraceClass (ℕ × ℕ) => F T) he

 theorem two_mode_push_val (U : JointFockUnitary) (T : FockTraceClass (ℕ × ℕ)) :
    (twoModePush U T).val=fockUnitaryChannel U T.val := by
  apply ContinuousLinearMap.ext
  intro x
  change U (T.val ((U : FockOperator (ℕ × ℕ)).adjoint x))=U (T.val (U.symm x))
  rw [U.adjoint_eq_symm]
  rfl

 theorem two_mode_push_norm (U : JointFockUnitary) (T : FockTraceClass (ℕ × ℕ)) :
    ‖twoModePush U T‖=‖T‖ := by
  change fockTraceNorm (twoModePush U T).val=fockTraceNorm T.val
  rw [two_mode_push_val]
  exact (fock_unitary_trace_class U T.val).2 T.property

 theorem implemented_joint_trace_weyl (U : JointFockUnitary) (S : JointPhaseMatrix)
    (hU : ImplementsJoint U S) (T : FockTraceClass (ℕ × ℕ)) (a : JointQuadratureDirection) :
    boundedPairing (jointWeyl a) (twoModePush U T)=
      boundedPairing (jointWeyl (jointWeylPullback S a)) T := by
  rw [twoModePush,isometry_push_pairing,joint_implemented_adjoint_weyl U S hU]

 def pairedWeylDirection (xi zeta : WeylSpace) : JointQuadratureDirection :=
  fun i => if i.1=0 then xi i.2 else zeta i.2

 theorem paired_weyl_operator (xi zeta : WeylSpace) :
    jointWeyl (pairedWeylDirection xi zeta)=fockTensorOperator (weyl xi) (weyl zeta) := by
  have h0 : jointWeylAmplitude (pairedWeylDirection xi zeta) 0=weylAmplitude xi := by
    simp [jointWeylAmplitude,pairedWeylDirection,weylAmplitude]
  have h1 : jointWeylAmplitude (pairedWeylDirection xi zeta) 1=weylAmplitude zeta := by
    simp [jointWeylAmplitude,pairedWeylDirection,weylAmplitude]
  simp only [jointWeyl,jointDisplacement,h0,h1,weyl]

 theorem directional_characteristic_injective (T R : FockTraceClass (ℕ × ℕ))
    (h : ∀ a : JointQuadratureDirection, boundedPairing (jointWeyl a) T=boundedPairing (jointWeyl a) R) : T=R := by
  apply joint_weyl_characteristic_injective
  funext xi zeta
  simpa only [paired_weyl_operator, jointWeylCharacteristic] using h (pairedWeylDirection xi zeta)

/-- The trace-class action is independent of the choice of implementing phase. -/
 theorem same_symplectic_implementer_action (U V : JointFockUnitary) (S : JointPhaseMatrix)
    (hU : ImplementsJoint U S) (hV : ImplementsJoint V S) (T : FockTraceClass (ℕ × ℕ)) :
    twoModePush U T=twoModePush V T := by
  apply directional_characteristic_injective
  intro a
  rw [implemented_joint_trace_weyl U S hU,implemented_joint_trace_weyl V S hV]

 theorem implemented_density_weyl (U : JointFockUnitary) (S : JointPhaseMatrix)
    (hU : ImplementsJoint U S) (rho : FockDensity (ℕ × ℕ)) (a : JointQuadratureDirection) :
    densityWeylCharacteristic (isometryPushDensity U.toLinearIsometry rho) a=
      densityWeylCharacteristic rho (jointWeylPullback S a) :=
  implemented_joint_trace_weyl U S hU (ofDensity rho) a

/-- Every finite-energy mixed input gets its same actual output domain and moments. -/
 theorem implemented_two_mode_moments (U : JointFockUnitary) (S : JointPhaseMatrix)
    (hU : ImplementsJoint U S) (rho : FockDensity (ℕ × ℕ)) (he : HasFiniteFockEnergy rho.operator) :
    HasFiniteFockEnergy (isometryPushDensity U.toLinearIsometry rho).operator ∧
      HasFockCovariance (isometryPushDensity U.toLinearIsometry rho).operator
        (S.mulVec (densityQuadratureMean rho he))
        (jointTransportedCovariance S 0 (finiteEnergyCovariance rho he)) := by
  have hw (a : JointQuadratureDirection) :
      densityWeylCharacteristic (isometryPushDensity U.toLinearIsometry rho) a=
        Complex.exp ((-jointQuadraticForm 0 a/2 : ℝ):ℂ)*
          densityWeylCharacteristic rho (jointWeylPullback S a) := by
    simpa [jointQuadraticForm] using implemented_density_weyl U S hU rho a
  simpa [jointTransportedCovariance] using gaussian_weyl_transport_actual_moments rho
    (isometryPushDensity U.toLinearIsometry rho) he S 0 (by simp) hw

end Mukanov.Bosonic

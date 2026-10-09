import Inflation.Symplectic.Williamson
import Inflation.Symplectic.FundamentalEvolution
import Inflation.Bosonic.TwoModeUnitaryTransport
import Inflation.Bosonic.SignedGaussianCharacteristic

/-! Signed Williamson identification of the same original trace-class operator.
An actual Hilbert unitary is constructed from the positive real covariance.
Its inverse acts on T itself before characteristic uniqueness and norm transfer. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open FockTraceClass Inflation.Sp4

 theorem williamson_inverse_covariance (V S : JointPhaseMatrix) (nu mu : ℝ)
    (hS : S*omega4*S.transpose=omega4)
    (hV : S*pairedDiagonal nu mu*S.transpose=V) :
    S⁻¹*V*(S⁻¹).transpose=pairedDiagonal nu mu := by
  have hi : S⁻¹*S=1 := paperSymplectic_inv_mul hS
  have hit : S.transpose*(S⁻¹).transpose=1 := by
    simpa only [Matrix.transpose_mul,Matrix.transpose_one] using congrArg Matrix.transpose hi
  rw [← hV]
  calc
    _ = (S⁻¹*S)*pairedDiagonal nu mu*(S.transpose*(S⁻¹).transpose) := by noncomm_ring
    _ = pairedDiagonal nu mu := by rw [hi,hit,one_mul,mul_one]

 theorem paired_diagonal_quadratic_form (nu mu : ℝ) (xi zeta : WeylSpace) :
    jointQuadraticForm (pairedDiagonal nu mu) (pairedWeylDirection xi zeta)=
      nu*‖xi‖^2+mu*‖zeta‖^2 := by
  simp [jointQuadraticForm,pairedDiagonal,pairedWeylDirection,EuclideanSpace.real_norm_sq_eq,
    Fintype.sum_prod_type,Fin.sum_univ_two]
  ring

 theorem original_williamson_conjugated_characteristic (T : FockTraceClass (ℕ × ℕ))
    (V S : JointPhaseMatrix) (nu mu : ℝ) (U : JointFockUnitary)
    (hS : S*omega4*S.transpose=omega4) (hD : S*pairedDiagonal nu mu*S.transpose=V)
    (hU : ImplementsJoint U S)
    (hT : ∀ a : JointQuadratureDirection, boundedPairing (jointWeyl a) T=
      Complex.exp ((-jointQuadraticForm V a/2 : ℝ):ℂ)) (xi zeta : WeylSpace) :
    jointWeylCharacteristic (twoModePush U.symm T) xi zeta=
      Complex.exp ((-nu*‖xi‖^2/2-mu*‖zeta‖^2/2 : ℝ):ℂ) := by
  have hUi : ImplementsJoint U.symm S⁻¹ :=
    implements_joint_inverse U S S⁻¹ hU (paperSymplectic_inv_mul hS)
  change boundedPairing (fockTensorOperator (weyl xi) (weyl zeta)) (twoModePush U.symm T)=_
  rw [← paired_weyl_operator,implemented_joint_trace_weyl U.symm S⁻¹ hUi T,hT,
    ← joint_quadratic_form_congruence,williamson_inverse_covariance V S nu mu hS hD,
    paired_diagonal_quadratic_form]
  congr 1
  push_cast
  ring

/-- Original-operator theorem. No implementing unitary or diagonal characteristic
appears as an input hypothesis; both are constructed and proved in the conclusion. -/
 theorem actual_trace_class_williamson (T : FockTraceClass (ℕ × ℕ))
    (V : JointPhaseMatrix) (hV : V.PosDef)
    (hT : ∀ a : JointQuadratureDirection, boundedPairing (jointWeyl a) T=
      Complex.exp ((-jointQuadraticForm V a/2 : ℝ):ℂ)) :
    ∃ (nu mu : ℝ) (S : JointPhaseMatrix) (U : JointFockUnitary),
      0 < nu ∧ 0 < mu ∧ S*omega4*S.transpose=omega4 ∧
      S*pairedDiagonal nu mu*S.transpose=V ∧ ImplementsJoint U S ∧
      (twoModePush U.symm T).val=signedGaussianPair nu mu ∧
      Real.log ‖T‖=max 0 (-Real.log (2*nu))+max 0 (-Real.log (2*mu)) := by
  obtain ⟨nu,mu,S,hn,hm,hS,hD⟩ := original_two_mode_williamson V hV
  let U := symplecticTwoUnitary S hS
  have hU : ImplementsJoint U S := symplectic_two_implements S hS
  have hc := original_williamson_conjugated_characteristic T V S nu mu U hS hD hU hT
  refine ⟨nu,mu,S,U,hn,hm,hS,hD,hU,
    signed_gaussian_pair_characteristic_unique nu mu hn hm _ hc,?_⟩
  have hnorm := signed_gaussian_pair_identified_log_norm nu mu hn hm _ hc
  rwa [two_mode_push_norm] at hnorm

end Inflation.Bosonic

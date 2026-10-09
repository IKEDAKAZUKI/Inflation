import Inflation.Bosonic.OneModeImplementation

/-! Actual tensor extension of a one-mode Hilbert unitary. Its inverse,
reference-spectator action and joint Weyl law are derived on original spaces. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open InnerProductSpace FockTraceClass

lemma amplified_unitary_inverse (U : OneFockUnitary) (kappa : Type)
    (x : FockSpace (ℕ × kappa)) :
    fockAmplifyMap (U.symm : FockOperator ℕ) (fockAmplifyMap (U : FockOperator ℕ) x) = x := by
  apply lp.ext
  funext p
  rcases p with ⟨m,r⟩
  rw [fock_amplify_map_apply,fock_slice_amplify_map]
  change U.symm (U (fockSlice r x)) m = x (m,r)
  rw [U.symm_apply_apply,fock_slice_apply]

def referenceUnitary (U : OneFockUnitary) (kappa : Type) :
    FockSpace (ℕ × kappa) ≃ₗᵢ[ℂ] FockSpace (ℕ × kappa) where
  toLinearEquiv :=
    { (fockAmplifyMap (U : FockOperator ℕ)).toLinearMap with
      invFun := fockAmplifyMap (U.symm : FockOperator ℕ)
      left_inv := amplified_unitary_inverse U kappa
      right_inv := amplified_unitary_inverse U.symm kappa }
  norm_map' := fock_amplify_isometry_norm U.toLinearIsometry

@[simp] lemma reference_unitary_product (U : OneFockUnitary) (kappa : Type)
    (x : FockSpace ℕ) (y : FockSpace kappa) :
    referenceUnitary U kappa (fockProduct x y) = fockProduct (U x) y :=
  fock_amplify_map_product (U : FockOperator ℕ) x y

lemma first_mode_joint_amplitude_system (M : OnePhaseMatrix) (a : JointQuadratureDirection) :
    jointWeylAmplitude (jointWeylPullback (firstModeMatrix M) a) 0 =
      weylAmplitude (oneWeylPullback M (WithLp.toLp 2 (fun j => a (0,j)))) := by
  simp [jointWeylAmplitude,jointWeylPullback,firstModeMatrix,oneWeylPullback,weylAmplitude,
    Fintype.sum_prod_type,Fin.sum_univ_two]

lemma first_mode_joint_amplitude_reference (M : OnePhaseMatrix) (a : JointQuadratureDirection) :
    jointWeylAmplitude (jointWeylPullback (firstModeMatrix M) a) 1 = jointWeylAmplitude a 1 := by
  simp [jointWeylAmplitude,jointWeylPullback,firstModeMatrix,weylAmplitude,Fintype.sum_prod_type,Fin.sum_univ_two]

/-- A proved first-mode Weyl law lifts to every joint vector with the reference unchanged. -/
theorem reference_unitary_joint_law (U : OneFockUnitary) (M : OnePhaseMatrix)
    (hU : ImplementsOne U M) : ImplementsJoint (referenceUnitary U ℕ) (firstModeMatrix M) := by
  intro a x
  let V := (referenceUnitary U ℕ : FockOperator (ℕ × ℕ))
  have he : (jointWeyl a).comp V = V.comp (jointWeyl (jointWeylPullback (firstModeMatrix M) a)) := by
    apply joint_operator_ext_exponential
    intro p
    change jointWeyl a (referenceUnitary U ℕ (jointExponential p)) =
      referenceUnitary U ℕ (jointWeyl (jointWeylPullback (firstModeMatrix M) a) (jointExponential p))
    simp only [jointExponential,reference_unitary_product,jointWeyl,jointDisplacement,
      fock_tensor_product,first_mode_joint_amplitude_system,first_mode_joint_amplitude_reference]
    change fockProduct (weyl (WithLp.toLp 2 (fun j => a (0,j))) (U (exponentialVector p.1))) _ = _
    rw [hU]
    rfl
  exact congrArg (fun A : FockOperator (ℕ × ℕ) => A x) he

end Inflation.Bosonic

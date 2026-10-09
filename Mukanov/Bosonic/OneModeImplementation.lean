import Mukanov.Bosonic.AncillaCompression
import Mukanov.Bosonic.JointImplementation
import Mukanov.Bosonic.IsometryChannels
import Mukanov.Bosonic.ChannelCharacteristicUniqueness

/-! Restrict an actually implemented M plus identity to the original one-mode
Fock space. All vacuum invariance and inverse properties are derived. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mukanov.Bosonic
open InnerProductSpace FockTraceClass

abbrev OneFockUnitary := FockSpace ℕ ≃ₗᵢ[ℂ] FockSpace ℕ

def oneWeylPullback (M : OnePhaseMatrix) (xi : WeylSpace) : WeylSpace :=
  WithLp.toLp 2 (fun j => ∑ i, xi i * M i j)

def ImplementsOne (U : OneFockUnitary) (M : OnePhaseMatrix) : Prop :=
  ∀ xi x, weyl xi (U x) = U (weyl (oneWeylPullback M xi) x)

def firstModeMatrix (M : OnePhaseMatrix) : JointPhaseMatrix := fun i j =>
  if i.1 = j.1 then (if i.1=0 then M i.2 j.2 else if i.2=j.2 then 1 else 0) else 0

def systemWeylDirection (xi : WeylSpace) : JointQuadratureDirection :=
  fun i => if i.1=0 then xi i.2 else 0

def ancillaWeylDirection (xi : WeylSpace) : JointQuadratureDirection :=
  fun i => if i.1=1 then xi i.2 else 0

lemma joint_system_weyl (xi : WeylSpace) :
    jointWeyl (systemWeylDirection xi) = jointDisplacement (weylAmplitude xi) 0 := by
  simp [jointWeyl, jointWeylAmplitude, systemWeylDirection, weylAmplitude]

lemma joint_ancilla_weyl (xi : WeylSpace) :
    jointWeyl (ancillaWeylDirection xi) = jointDisplacement 0 (weylAmplitude xi) := by
  simp [jointWeyl, jointWeylAmplitude, ancillaWeylDirection, weylAmplitude]

lemma first_mode_system_pullback (M : OnePhaseMatrix) (xi : WeylSpace) :
    jointWeylPullback (firstModeMatrix M) (systemWeylDirection xi) =
      systemWeylDirection (oneWeylPullback M xi) := by
  funext ⟨s,j⟩
  fin_cases s <;>
    simp [jointWeylPullback, firstModeMatrix, systemWeylDirection, oneWeylPullback,
      Fintype.sum_prod_type, Fin.sum_univ_two]

lemma first_mode_ancilla_pullback (M : OnePhaseMatrix) (xi : WeylSpace) :
    jointWeylPullback (firstModeMatrix M) (ancillaWeylDirection xi) = ancillaWeylDirection xi := by
  funext ⟨s,j⟩
  fin_cases s <;>
    simp [jointWeylPullback, firstModeMatrix, ancillaWeylDirection, Fintype.sum_prod_type,
      Fin.sum_univ_two, show ∀ j : Fin 2, j=0 ∨ j=1 from fun j => by fin_cases j <;> simp]

/-- The unchanged ancillary Weyl algebra follows from the implemented block matrix. -/
theorem first_mode_commutes_ancilla (U : JointFockUnitary) (M : OnePhaseMatrix)
    (hU : ImplementsJoint U (firstModeMatrix M)) : CommutesAncilla U := by
  intro a x
  obtain ⟨xi,rfl⟩ := weyl_amplitude_surjective a
  have h := hU (ancillaWeylDirection xi) x
  simpa only [first_mode_ancilla_pullback, joint_ancilla_weyl] using h

lemma system_weyl_vacuum_insert (xi : WeylSpace) (x : FockSpace ℕ) :
    jointWeyl (systemWeylDirection xi) (ancillaVacuumInsert x) =
      ancillaVacuumInsert (weyl xi x) := by
  rw [joint_system_weyl]
  simp only [ancillaVacuumInsert, fock_right_embed_apply, jointDisplacement,
    fock_tensor_product, displacement_zero, ContinuousLinearMap.id_apply, weyl]

/-- The restricted implementer is an actual original one-mode Hilbert unitary. -/
def restrictedOneUnitary (U : JointFockUnitary) (M : OnePhaseMatrix)
    (hU : ImplementsJoint U (firstModeMatrix M)) : OneFockUnitary :=
  ancillaRestrictedUnitary U (first_mode_commutes_ancilla U M hU)

theorem restricted_one_implements (U : JointFockUnitary) (M : OnePhaseMatrix)
    (hU : ImplementsJoint U (firstModeMatrix M)) : ImplementsOne (restrictedOneUnitary U M hU) M := by
  intro xi x
  apply ancilla_vacuum_insert_injective
  rw [← system_weyl_vacuum_insert]
  change jointWeyl (systemWeylDirection xi)
    (ancillaVacuumInsert (ancillaRestrictedUnitary U (first_mode_commutes_ancilla U M hU) x)) = _
  rw [ancilla_restricted_intertwines, hU, first_mode_system_pullback, system_weyl_vacuum_insert]
  exact (ancilla_restricted_intertwines U (first_mode_commutes_ancilla U M hU) _).symm

lemma one_pullback_one (xi : WeylSpace) : oneWeylPullback (1 : OnePhaseMatrix) xi = xi := by
  ext j
  simp [oneWeylPullback, Matrix.one_apply]

lemma one_pullback_mul (M N : OnePhaseMatrix) (xi : WeylSpace) :
    oneWeylPullback N (oneWeylPullback M xi) = oneWeylPullback (M*N) xi := by
  ext j
  simp only [oneWeylPullback, WithLp.ofLp_toLp, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  ring

lemma implements_one_comp (U V : OneFockUnitary) (M N : OnePhaseMatrix)
    (hU : ImplementsOne U M) (hV : ImplementsOne V N) : ImplementsOne (V.trans U) (M*N) := by
  intro xi x
  change weyl xi (U (V x)) = U (V (weyl (oneWeylPullback (M*N) xi) x))
  rw [hU, hV, one_pullback_mul]

lemma implements_one_inverse (U : OneFockUnitary) (M N : OnePhaseMatrix)
    (hU : ImplementsOne U M) (hNM : N*M=1) : ImplementsOne U.symm N := by
  intro xi x
  apply U.injective
  have h := hU (oneWeylPullback N xi) (U.symm x)
  rw [one_pullback_mul, hNM, one_pullback_one, U.apply_symm_apply] at h
  simpa only [U.apply_symm_apply] using h.symm

def implementedOneChannel (U : OneFockUnitary) : FockChannel ℕ ℕ :=
  isometryFockChannel U.toLinearIsometry

/-- Actual Heisenberg action returned to the original trace-class pairing. -/
theorem implemented_one_channel_weyl (U : OneFockUnitary) (M : OnePhaseMatrix)
    (hU : ImplementsOne U M) (T : FockTraceClass ℕ) (xi : WeylSpace) :
    fockTrace (((implementedOneChannel U).map T).val * weyl xi) =
      fockTrace (T.val * weyl (oneWeylPullback M xi)) := by
  change actualWeylCharacteristic ((implementedOneChannel U).map T) xi =
    actualWeylCharacteristic T (oneWeylPullback M xi)
  rw [actual_weyl_characteristic_pairing, actual_weyl_characteristic_pairing]
  change boundedPairing (weyl xi) (isometryPush U.toLinearIsometry T) = _
  rw [isometry_push_pairing]
  have hA : U.toLinearIsometry.toContinuousLinearMap.adjoint.comp
      ((weyl xi).comp U.toLinearIsometry.toContinuousLinearMap) = weyl (oneWeylPullback M xi) := by
    apply ContinuousLinearMap.ext
    intro x
    change U.toLinearIsometry.toContinuousLinearMap.adjoint (weyl xi (U x)) = _
    rw [hU]
    have hi := (ContinuousLinearMap.norm_map_iff_adjoint_comp_self U.toLinearIsometry.toContinuousLinearMap).mp U.norm_map
    exact congrArg (fun A : FockOperator ℕ => A (weyl (oneWeylPullback M xi) x)) hi
  rw [hA]

end Mukanov.Bosonic

import Inflation.Bosonic.PositionWeyl
import Inflation.Bosonic.OneModeImplementation

/-! Sharp position PVM under an actual input unitary, on the same Fock space. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open MeasureTheory InnerProductSpace Filter Topology FockTraceClass
open scoped ENNReal ComplexOrder

def unitaryObservablePullback (U : OneFockUnitary) (A : FockOperator ℕ) : FockOperator ℕ :=
  (U : FockOperator ℕ).adjoint.comp (A.comp (U : FockOperator ℕ))

lemma unitary_observable_apply (U : OneFockUnitary) (A : FockOperator ℕ) (x : FockSpace ℕ) :
    unitaryObservablePullback U A x=U.symm (A (U x)) := by
  simp only [unitaryObservablePullback,ContinuousLinearMap.comp_apply,LinearIsometryEquiv.adjoint_eq_symm]
  rfl

lemma unitary_observable_pairing (U : OneFockUnitary) (A : FockOperator ℕ) (x y : FockSpace ℕ) :
    inner ℂ x (unitaryObservablePullback U A y)=inner ℂ (U x) (A (U y)) := by
  simp only [unitaryObservablePullback,ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right]
  rfl

lemma unitary_observable_comp (U : OneFockUnitary) (A B : FockOperator ℕ) :
    (unitaryObservablePullback U A).comp (unitaryObservablePullback U B)=
      unitaryObservablePullback U (A.comp B) := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [ContinuousLinearMap.comp_apply,unitary_observable_apply,U.apply_symm_apply]

lemma unitary_observable_adjoint (U : OneFockUnitary) (A : FockOperator ℕ) :
    (unitaryObservablePullback U A).adjoint=unitaryObservablePullback U A.adjoint := by
  simp only [unitaryObservablePullback,ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint,ContinuousLinearMap.comp_assoc]

lemma unitary_observable_one (U : OneFockUnitary) : unitaryObservablePullback U 1=1 := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [unitary_observable_apply,one_apply_eq_self,U.symm_apply_apply]

lemma unitary_observable_weyl (U : OneFockUnitary) (M : OnePhaseMatrix) (hU : ImplementsOne U M) (xi : WeylSpace) :
    unitaryObservablePullback U (weyl xi)=weyl (oneWeylPullback M xi) := by
  apply ContinuousLinearMap.ext
  intro x
  rw [unitary_observable_apply,hU,U.symm_apply_apply]

lemma unitary_observable_state_pairing (U : OneFockUnitary) (A : FockOperator ℕ) (T : FockTraceClass ℕ) :
    boundedPairing A ((implementedOneChannel U).map T)=boundedPairing (unitaryObservablePullback U A) T := by
  have he : (boundedPairing A).comp (implementedOneChannel U).map=boundedPairing (unitaryObservablePullback U A) := by
    apply trace_map_ext_matrix_units
    intro i j
    change boundedPairing A (isometryPush U.toLinearIsometry (rankOneOp (ket i) (ket j))) = _
    rw [isometryPush_rankOne,trace_pairing_rank_one_image,trace_pairing_rank_one_image,
      unitary_observable_pairing]
    rfl
  exact congrArg (fun L : FockTraceClass ℕ →L[ℂ] ℂ => L T) he

def unitaryPositionPVM (U : OneFockUnitary) (B : Set ℝ) (hB : MeasurableSet B) : FockOperator ℕ :=
  unitaryObservablePullback U (positionPVM B hB)

@[simp] theorem unitary_position_pvm_one (U : OneFockUnitary) :
    unitaryPositionPVM U Set.univ MeasurableSet.univ=1 := by
  rw [unitaryPositionPVM,position_pvm_univ,unitary_observable_one]

theorem unitary_position_pvm_intersection (U : OneFockUnitary)
    (B C : Set ℝ) (hB : MeasurableSet B) (hC : MeasurableSet C) :
    (unitaryPositionPVM U B hB).comp (unitaryPositionPVM U C hC)=
      unitaryPositionPVM U (B ∩ C) (hB.inter hC) := by
  rw [unitaryPositionPVM,unitaryPositionPVM,unitary_observable_comp,position_pvm_intersection]
  rfl

@[simp] theorem unitary_position_pvm_adjoint (U : OneFockUnitary) (B : Set ℝ) (hB : MeasurableSet B) :
    (unitaryPositionPVM U B hB).adjoint=unitaryPositionPVM U B hB := by
  rw [unitaryPositionPVM,unitary_observable_adjoint,position_pvm_adjoint]

end Inflation.Bosonic

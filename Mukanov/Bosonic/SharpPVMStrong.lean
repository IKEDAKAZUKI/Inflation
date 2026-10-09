import Mukanov.Bosonic.StrongProjectionSums
import Mukanov.Bosonic.RankOnePVM

/-! Strong countable additivity of the original sharp quadrature PVMs.
The finite partial sums converge in Hilbert norm on every Fock vector. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mukanov.Bosonic
open MeasureTheory InnerProductSpace Filter Topology
open scoped ENNReal ComplexOrder

@[simp] theorem position_pvm_empty : positionPVM ∅ MeasurableSet.empty=0 := by
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  rw [position_pvm_pairing]
  simp

/-- The original position PVM is countably additive in the strong operator topology. -/
theorem position_pvm_strongly_additive (B : ℕ → Set ℝ)
    (hB : ∀ n, MeasurableSet (B n))
    (hd : Pairwise (fun i j => Disjoint (B i) (B j))) (x : FockSpace ℕ) :
    HasSum (fun n => positionPVM (B n) (hB n) x)
      (positionPVM (⋃ n, B n) (MeasurableSet.iUnion hB) x) := by
  apply projection_hasSum_of_weak (fun n => positionPVM (B n) (hB n))
    (positionPVM (⋃ n, B n) (MeasurableSet.iUnion hB))
    (fun n => position_pvm_adjoint (B n) (hB n))
    (fun n => position_pvm_idempotent (B n) (hB n))
  · intro i j hij
    rw [position_pvm_intersection]
    have he : B i ∩ B j=∅ := Set.disjoint_iff_inter_eq_empty.mp (hd hij)
    simp only [he,position_pvm_empty]
  · intro i
    rw [position_pvm_intersection]
    have he : B i ∩ (⋃ n, B n)=B i := Set.inter_eq_left.mpr (Set.subset_iUnion B i)
    simp only [he]
  · exact position_pvm_countably_additive B hB hd

/-- Actual input-unitary transport preserves strong additivity. -/
theorem unitary_position_pvm_strongly_additive (U : OneFockUnitary)
    (B : ℕ → Set ℝ) (hB : ∀ n, MeasurableSet (B n))
    (hd : Pairwise (fun i j => Disjoint (B i) (B j))) (x : FockSpace ℕ) :
    HasSum (fun n => unitaryPositionPVM U (B n) (hB n) x)
      (unitaryPositionPVM U (⋃ n, B n) (MeasurableSet.iUnion hB) x) := by
  have h := (U.symm : FockOperator ℕ).hasSum
    (position_pvm_strongly_additive B hB hd (U x))
  change HasSum (fun n => U.symm (positionPVM (B n) (hB n) (U x)))
    (U.symm (positionPVM (⋃ n, B n) (MeasurableSet.iUnion hB) (U x))) at h
  simpa only [unitaryPositionPVM,unitary_observable_apply] using h

/-- The same joint spectral measure of X R is strongly countably additive,
including its singular line-supported outcome geometry. -/
theorem rank_one_pvm_strongly_additive (X : Mat2) (hdX : Matrix.det X=0) (hX : X ≠ 0)
    (B : ℕ → Set (ℝ × ℝ)) (hB : ∀ n, MeasurableSet (B n))
    (hd : Pairwise (fun i j => Disjoint (B i) (B j))) (x : FockSpace ℕ) :
    HasSum (fun n => rankOneJointPVM X hdX hX (B n) (hB n) x)
      (rankOneJointPVM X hdX hX (⋃ n, B n) (MeasurableSet.iUnion hB) x) := by
  have h := unitary_position_pvm_strongly_additive (rankOneMeasurementUnitary X hdX hX)
    (fun n => rankOneOutcomeMap X hdX hX ⁻¹' B n)
    (fun n => (hB n).preimage (rank_one_outcome_continuous X hdX hX).measurable)
    (fun i j hij => (hd hij).preimage _) x
  simpa only [rankOneJointPVM,Set.preimage_iUnion] using h

end Mukanov.Bosonic

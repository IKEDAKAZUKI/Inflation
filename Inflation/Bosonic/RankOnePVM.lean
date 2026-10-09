import Inflation.Bosonic.RankOneGaussian
import Inflation.Bosonic.UnitaryPositionPVM
import Inflation.Bosonic.PositionOutcomeWeights

/-! The joint sharp PVM of the original commuting rank-one response.
The real outcome is pushed to the original line lambda=v*q in phase space. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open MeasureTheory InnerProductSpace Filter Topology FockTraceClass
open scoped ENNReal ComplexOrder

def rankOneMeasurementUnitary (X : Mat2) (hd : Matrix.det X=0) (hX : X ≠ 0) : OneFockUnitary :=
  symplecticOneUnitary (quadratureInputMatrix (rankOneFactors X hd hX).input)
    (quadrature_input_det _ (rankOneFactors X hd hX).input_ne_zero)

def rankOneOutcomeMap (X : Mat2) (hd : Matrix.det X=0) (hX : X ≠ 0) (q : ℝ) : ℝ × ℝ :=
  ((rankOneFactors X hd hX).output 0*q,(rankOneFactors X hd hX).output 1*q)

lemma rank_one_outcome_continuous (X : Mat2) (hd : Matrix.det X=0) (hX : X ≠ 0) :
    Continuous (rankOneOutcomeMap X hd hX) := by unfold rankOneOutcomeMap; fun_prop

def rankOneJointPVM (X : Mat2) (hd : Matrix.det X=0) (hX : X ≠ 0)
    (B : Set (ℝ × ℝ)) (hB : MeasurableSet B) : FockOperator ℕ :=
  unitaryPositionPVM (rankOneMeasurementUnitary X hd hX) (rankOneOutcomeMap X hd hX ⁻¹' B)
    (hB.preimage (rank_one_outcome_continuous X hd hX).measurable)

/-- Normalization on the complete two-dimensional outcome space. -/
theorem rank_one_pvm_univ (X : Mat2) (hd : Matrix.det X=0) (hX : X ≠ 0) :
    rankOneJointPVM X hd hX Set.univ MeasurableSet.univ=1 := by
  simp only [rankOneJointPVM,Set.preimage_univ,unitary_position_pvm_one]

/-- The pushed observable is a genuine projection-valued measure. -/
theorem rank_one_pvm_intersection (X : Mat2) (hd : Matrix.det X=0) (hX : X ≠ 0)
    (B C : Set (ℝ × ℝ)) (hB : MeasurableSet B) (hC : MeasurableSet C) :
    (rankOneJointPVM X hd hX B hB).comp (rankOneJointPVM X hd hX C hC) =
      rankOneJointPVM X hd hX (B ∩ C) (hB.inter hC) := by
  simp only [rankOneJointPVM,unitary_position_pvm_intersection,Set.preimage_inter]

lemma rank_one_pvm_adjoint (X : Mat2) (hd : Matrix.det X=0) (hX : X ≠ 0)
    (B : Set (ℝ × ℝ)) (hB : MeasurableSet B) :
    (rankOneJointPVM X hd hX B hB).adjoint=rankOneJointPVM X hd hX B hB :=
  unitary_position_pvm_adjoint _ _ _

theorem rank_one_pvm_positive (X : Mat2) (hd : Matrix.det X=0) (hX : X ≠ 0)
    (B : Set (ℝ × ℝ)) (hB : MeasurableSet B) : 0 ≤ rankOneJointPVM X hd hX B hB := by
  have he : (rankOneJointPVM X hd hX B hB).adjoint.comp (rankOneJointPVM X hd hX B hB)=
      rankOneJointPVM X hd hX B hB := by
    rw [rank_one_pvm_adjoint,rank_one_pvm_intersection]
    simp only [Set.inter_self]
  rw [← he]
  exact (ContinuousLinearMap.nonneg_iff_isPositive _).mpr (ContinuousLinearMap.isPositive_adjoint_comp_self _)

theorem rank_one_pvm_countably_additive (X : Mat2) (hdX : Matrix.det X=0) (hX : X ≠ 0)
    (B : ℕ → Set (ℝ × ℝ)) (hB : ∀ n, MeasurableSet (B n))
    (hd : Pairwise (fun i j => Disjoint (B i) (B j))) (x y : FockSpace ℕ) :
    HasSum (fun n => inner ℂ x (rankOneJointPVM X hdX hX (B n) (hB n) y))
      (inner ℂ x (rankOneJointPVM X hdX hX (⋃ n, B n) (MeasurableSet.iUnion hB) y)) := by
  let U := rankOneMeasurementUnitary X hdX hX
  have hs := position_pvm_countably_additive (fun n => rankOneOutcomeMap X hdX hX ⁻¹' B n)
    (fun n => (hB n).preimage (rank_one_outcome_continuous X hdX hX).measurable)
    (fun i j hij => (hd hij).preimage _) (U x) (U y)
  simpa only [rankOneJointPVM,unitaryPositionPVM,unitary_observable_pairing,Set.preimage_iUnion,U] using hs

/-- The original measurement probabilities, including singular outcome support. -/
theorem rank_one_pvm_state_weights (X : Mat2) (hd : Matrix.det X=0) (hX : X ≠ 0)
    (B : Set (ℝ × ℝ)) (hB : MeasurableSet B) (T : FockTraceClass ℕ) :
    (∫ q in rankOneOutcomeMap X hd hX ⁻¹' B, positionOutcomeDensity ((rankOneInputChannel X hd hX).map T) q) =
      boundedPairing (rankOneJointPVM X hd hX B hB) T := by
  rw [position_outcome_set_trace _ (hB.preimage (rank_one_outcome_continuous X hd hX).measurable)]
  exact unitary_observable_state_pairing (rankOneMeasurementUnitary X hd hX) _ T

def rankOneMeasurementFourier (X : Mat2) (hd : Matrix.det X=0) (hX : X ≠ 0) (xi : WeylSpace) :
    FockOperator ℕ :=
  unitaryObservablePullback (rankOneMeasurementUnitary X hd hX)
    (positionSpectralIntegral (positionPhase (responseScalar (rankOneFactors X hd hX).output xi))
      (position_phase_continuous _).aestronglyMeasurable 1 (fun q => (position_phase_norm _ q).le))

/-- Fourier operators of the same joint PVM have exactly zero measurement noise. -/
theorem rank_one_pvm_fourier (X : Mat2) (hd : Matrix.det X=0) (hX : X ≠ 0) (xi : WeylSpace) :
    rankOneMeasurementFourier X hd hX xi=weyl (oneWeylPullback X xi) := by
  rw [rankOneMeasurementFourier,position_pvm_fourier]
  rw [unitary_observable_weyl (rankOneMeasurementUnitary X hd hX)
    (quadratureInputMatrix (rankOneFactors X hd hX).input)
    (symplectic_one_implements _ (quadrature_input_det _ (rankOneFactors X hd hX).input_ne_zero))]
  have he := one_pullback_mul (columnResponse (rankOneFactors X hd hX).output)
    (quadratureInputMatrix (rankOneFactors X hd hX).input) xi
  rw [column_response_pullback,rank_one_factor_response X (rankOneFactors X hd hX)] at he
  rw [he]

end Inflation.Bosonic

import Mukanov.Bosonic.RankOneGaussianIntegral
import Mukanov.Bosonic.ActualPhaseConjugatingEB
import Mukanov.Bosonic.SharpBoundaryExample

/-! Independently stated original-source specifications for external review v30.
Original Theorem 1 retains tau<=0, arbitrary reference types and all density
inputs. The rank-one construction retains the original X,Y and noise boundary. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder ENNReal
namespace Mukanov.PaperSpecV40
open Mukanov.Bosonic Mukanov.Bosonic.FockTraceClass MeasureTheory InnerProductSpace

def OriginalOntoPositionRealization : Prop :=
  positionAnalysis.adjoint.comp positionAnalysis=ContinuousLinearMap.id ℂ (FockSpace ℕ) ∧
    positionAnalysis.comp positionAnalysis.adjoint=ContinuousLinearMap.id ℂ PositionL2

theorem originalOntoPositionRealization_checked : OriginalOntoPositionRealization :=
  ⟨position_analysis_adjoint_identity,position_analysis_coisometry⟩

def OriginalSharpPositionNormalization : Prop := positionPVM Set.univ MeasurableSet.univ=1

theorem originalSharpPositionNormalization_checked : OriginalSharpPositionNormalization := position_pvm_univ

def OriginalSharpPositionIntersection : Prop :=
  ∀ (B C : Set ℝ) (hB : MeasurableSet B) (hC : MeasurableSet C),
    (positionPVM B hB).comp (positionPVM C hC)=positionPVM (B ∩ C) (hB.inter hC)

theorem originalSharpPositionIntersection_checked : OriginalSharpPositionIntersection := position_pvm_intersection

def OriginalSharpPositionCountableAdditivity : Prop :=
  ∀ (B : ℕ → Set ℝ) (hB : ∀ n, MeasurableSet (B n)),
    Pairwise (fun i j => Disjoint (B i) (B j)) → ∀ x y : FockSpace ℕ,
      HasSum (fun n => inner ℂ x (positionPVM (B n) (hB n) y))
        (inner ℂ x (positionPVM (⋃ n, B n) (MeasurableSet.iUnion hB) y))

theorem originalSharpPositionCountableAdditivity_checked : OriginalSharpPositionCountableAdditivity :=
  position_pvm_countably_additive

def OriginalSharpPositionFourier : Prop :=
  ∀ t : ℝ,
    positionSpectralIntegral (positionPhase t) (position_phase_continuous t).aestronglyMeasurable
      1 (fun q => (position_phase_norm t q).le)=weyl (positionWeylParameter t)

theorem originalSharpPositionFourier_checked : OriginalSharpPositionFourier := position_pvm_fourier

def OriginalTraceClassOutcomeConstruction : Prop :=
  ∀ (ι κ : Type) (J : FockSpace ι →ₗᵢ[ℂ] RealL2 (FockSpace κ)) (T : FockTraceClass ι),
    ‖spectralReduction J T‖ ≤ ‖T‖ ∧
    Integrable (fun q : ℝ => spectralReduction J T q) ∧
      trace (realSetIntegral Set.univ (spectralReduction J T))=trace T

theorem originalTraceClassOutcomeConstruction_checked : OriginalTraceClassOutcomeConstruction :=
  fun _ _ J T => ⟨spectral_reduction_norm J T,L1.integrable_coeFn _,spectral_reduction_trace J T⟩

def OriginalNonzeroRankOneFactors : Prop :=
  ∀ X : Mat2, Matrix.det X=0 → X ≠ 0 →
    ∃ u v : Fin 2 → ℝ, u ≠ 0 ∧ v ≠ 0 ∧ ∀ i j, X i j=v i*u j

theorem originalNonzeroRankOneFactors_checked : OriginalNonzeroRankOneFactors := rank_one_response_factors

def OriginalRankOneJointNormalization : Prop :=
  ∀ (X : Mat2) (hd : Matrix.det X=0) (hX : X ≠ 0),
    rankOneJointPVM X hd hX Set.univ MeasurableSet.univ=1

theorem originalRankOneJointNormalization_checked : OriginalRankOneJointNormalization := rank_one_pvm_univ

def OriginalRankOneJointProjections : Prop :=
  ∀ (X : Mat2) (hd : Matrix.det X=0) (hX : X ≠ 0)
    (B C : Set (ℝ × ℝ)) (hB : MeasurableSet B) (hC : MeasurableSet C),
    0 ≤ rankOneJointPVM X hd hX B hB ∧
      (rankOneJointPVM X hd hX B hB).adjoint=rankOneJointPVM X hd hX B hB ∧
      (rankOneJointPVM X hd hX B hB).comp (rankOneJointPVM X hd hX C hC)=
        rankOneJointPVM X hd hX (B ∩ C) (hB.inter hC)

theorem originalRankOneJointProjections_checked : OriginalRankOneJointProjections :=
  fun X hd hX B C hB hC => ⟨rank_one_pvm_positive X hd hX B hB,
    rank_one_pvm_adjoint X hd hX B hB,rank_one_pvm_intersection X hd hX B C hB hC⟩

def OriginalRankOneJointCountableAdditivity : Prop :=
  ∀ (X : Mat2) (hd : Matrix.det X=0) (hX : X ≠ 0)
    (B : ℕ → Set (ℝ × ℝ)) (hB : ∀ n, MeasurableSet (B n)),
    Pairwise (fun i j => Disjoint (B i) (B j)) → ∀ x y : FockSpace ℕ,
      HasSum (fun n => inner ℂ x (rankOneJointPVM X hd hX (B n) (hB n) y))
        (inner ℂ x (rankOneJointPVM X hd hX (⋃ n, B n) (MeasurableSet.iUnion hB) y))

theorem originalRankOneJointCountableAdditivity_checked : OriginalRankOneJointCountableAdditivity :=
  rank_one_pvm_countably_additive

def OriginalRankOneJointFourier : Prop :=
  ∀ (X : Mat2) (hd : Matrix.det X=0) (hX : X ≠ 0) (xi : WeylSpace),
    rankOneMeasurementFourier X hd hX xi=weyl (oneWeylPullback X xi)

theorem originalRankOneJointFourier_checked : OriginalRankOneJointFourier := rank_one_pvm_fourier

def OriginalRankOneStateWeightedPVM : Prop :=
  ∀ (X : Mat2) (hd : Matrix.det X=0) (hX : X ≠ 0)
    (B : Set (ℝ × ℝ)) (hB : MeasurableSet B) (T : FockTraceClass ℕ),
    (∫ q in rankOneOutcomeMap X hd hX ⁻¹' B, positionOutcomeDensity ((rankOneInputChannel X hd hX).map T) q)=
      boundedPairing (rankOneJointPVM X hd hX B hB) T

theorem originalRankOneStateWeightedPVM_checked : OriginalRankOneStateWeightedPVM := rank_one_pvm_state_weights

def OriginalRankOnePositiveWeights : Prop :=
  ∀ (X : Mat2) (hd : Matrix.det X=0) (hX : X ≠ 0) (T : FockTraceClass ℕ),
    0 ≤ T.val → ∀ᵐ q ∂(volume : Measure ℝ), 0 ≤ rankOneMeasurementWeight X hd hX T q

theorem originalRankOnePositiveWeights_checked : OriginalRankOnePositiveWeights := rank_one_measurement_weight_positive

def OriginalRankOneWeightNormalization : Prop :=
  ∀ (X : Mat2) (hd : Matrix.det X=0) (hX : X ≠ 0) (T : FockTraceClass ℕ),
    Integrable (rankOneMeasurementWeight X hd hX T) ∧
      (∫ q : ℝ, rankOneMeasurementWeight X hd hX T q)=trace T

theorem originalRankOneWeightNormalization_checked : OriginalRankOneWeightNormalization := rank_one_measurement_normalization

def OriginalRankOneMeasurementNorm : Prop :=
  ∀ (X : Mat2) (hd : Matrix.det X=0) (hX : X ≠ 0) (T : FockTraceClass ℕ),
    (∫ q : ℝ, ‖rankOneMeasurementWeight X hd hX T q‖) ≤ ‖T‖

theorem originalRankOneMeasurementNorm_checked : OriginalRankOneMeasurementNorm := rank_one_measurement_norm

def OriginalRankOnePreparedDensities : Prop :=
  ∀ (X Y : Mat2) (hd : Matrix.det X=0) (hX : X ≠ 0)
    (hY : Y.PosSemidef) (hy : 1/2 ≤ Real.sqrt (Matrix.det Y)) (q : ℝ),
    IsDensity (rankOnePreparedState X Y hd hX hY hy q)

theorem originalRankOnePreparedDensities_checked : OriginalRankOnePreparedDensities := rank_one_prepared_state_density

def OriginalRankOnePreparedCharacteristic : Prop :=
  ∀ (X Y : Mat2) (hd : Matrix.det X=0) (hX : X ≠ 0)
    (hY : Y.PosSemidef) (hy : 1/2 ≤ Real.sqrt (Matrix.det Y)) (q : ℝ) (xi : WeylSpace),
    fockTrace ((rankOnePreparedState X Y hd hX hY hy q).val * weyl xi) =
      Complex.exp ((-oneCovarianceForm Y xi/2 : ℝ):ℂ) *
        positionPhase (responseScalar (rankOneFactors X hd hX).output xi) q

theorem originalRankOnePreparedCharacteristic_checked : OriginalRankOnePreparedCharacteristic := rank_one_prepared_state_weyl

def OriginalRankOneSameChannelIntegral : Prop :=
  ∀ (C : FockChannel ℕ ℕ) (X Y : Mat2) (_hC : ActualGaussianWeylLaw C X Y)
    (hd : Matrix.det X=0) (hX : X ≠ 0) (hY : Y.PosSemidef)
    (hy : 1/2 ≤ Real.sqrt (Matrix.det Y)) (T : FockTraceClass ℕ),
    Integrable (fun q : ℝ => rankOneMeasurementWeight X hd hX T q • rankOnePreparedState X Y hd hX hY hy q) ∧
      C.map T=∫ q : ℝ, rankOneMeasurementWeight X hd hX T q • rankOnePreparedState X Y hd hX hY hy q

theorem originalRankOneSameChannelIntegral_checked : OriginalRankOneSameChannelIntegral :=
  actual_rank_one_state_weighted_integral

def OriginalRankOneEveryReferenceIntegral : Prop :=
  ∀ (C : FockChannel ℕ ℕ) (X Y : Mat2) (_hC : ActualGaussianWeylLaw C X Y)
    (hd : Matrix.det X=0) (hX : X ≠ 0) (hY : Y.PosSemidef)
    (hy : 1/2 ≤ Real.sqrt (Matrix.det Y)) (κ : Type) (T : FockTraceClass (ℕ × κ)),
    let out := sharpCoherentOutput (rankOneCoreVector X Y hd hX)
    let J := preparedSpectralIsometry (positionReferenceIsometry (κ:=κ)) out
      (sharp_coherent_output_continuous _) (sharp_coherent_output_norm _)
    let pre := rankOneInputChannel X hd hX
    let post := sharpGaussianPost Y hY hy
    Integrable (fun q : ℝ => post.tensor κ (spectralReduction J (pre.tensor κ T) q)) ∧
      C.tensor κ T=∫ q : ℝ, post.tensor κ (spectralReduction J (pre.tensor κ T) q)

theorem originalRankOneEveryReferenceIntegral_checked : OriginalRankOneEveryReferenceIntegral :=
  actual_rank_one_reference_integral

def OriginalRankOneZeroMeasurementNoise : Prop :=
  ∀ (C : FockChannel ℕ ℕ) (X Y : Mat2) (_hC : ActualGaussianWeylLaw C X Y)
    (hd : Matrix.det X=0) (hX : X ≠ 0) (_hY : Y.PosSemidef)
    (_hy : 1/2 ≤ Real.sqrt (Matrix.det Y)) (T : FockTraceClass ℕ) (xi : WeylSpace),
    (∫ q : ℝ, positionPhase (responseScalar (rankOneFactors X hd hX).output xi) q *
      rankOneMeasurementWeight X hd hX T q)=fockTrace (T.val * weyl (oneWeylPullback X xi))

theorem originalRankOneZeroMeasurementNoise_checked : OriginalRankOneZeroMeasurementNoise :=
  rank_one_measurement_characteristic

def OriginalAllRankEBSufficiency : Prop :=
  ∀ (C : FockChannel ℕ ℕ) (X Y : Mat2), ActualGaussianWeylLaw C X Y → Y.PosSemidef →
    (1+|Matrix.det X|)/2 ≤ Real.sqrt (Matrix.det Y) →
      ∀ (κ : Type) (T : FockTraceClass (ℕ × κ)), IsDensity T → IsSeparable (C.tensor κ T)

theorem originalAllRankEBSufficiency_checked : OriginalAllRankEBSufficiency := actual_gaussian_eb_of_threshold

/-- Literal original Theorem 1, retaining the full nonpositive condition. -/
def OriginalTheoremOne : Prop :=
  ∀ (C : FockChannel ℕ ℕ) (data : GaussianChannel1), ActualGaussianWeylLaw C data.X data.Y →
    data.Physical → Matrix.det data.X ≤ 0 →
      ∀ (κ : Type) (T : FockTraceClass (ℕ × κ)), IsDensity T → IsSeparable (C.tensor κ T)

theorem originalTheoremOne_checked : OriginalTheoremOne := original_nonpositive_response_all_reference_separable

def OriginalNonpositiveSameSourceZero : Prop :=
  ∀ (C : FockChannel ℕ ℕ) (data : GaussianChannel1), ActualGaussianWeylLaw C data.X data.Y →
    data.Physical → Matrix.det data.X ≤ 0 → ∀ (n : ℝ) (hn : 0 < n),
      Real.log ‖C.sourceTMSVOutputPT n hn‖=0

theorem originalNonpositiveSameSourceZero_checked : OriginalNonpositiveSameSourceZero := nonpositive_response_source_log_zero

def OriginalNonzeroBoundaryRetainsInputDependence : Prop :=
  IsDensity sharpBoundaryInput ∧ Matrix.det (columnResponse sharpBoundaryVector)=0 ∧
    columnResponse sharpBoundaryVector ≠ 0 ∧ sharpBoundaryChannel.IsEntanglementBreaking ∧
      sharpBoundaryChannel.map sharpBoundaryInput ≠ sharpBoundaryChannel.map numberVacuum

theorem originalNonzeroBoundaryRetainsInputDependence_checked : OriginalNonzeroBoundaryRetainsInputDependence :=
  ⟨sharp_boundary_input_density,sharp_boundary_response.1,sharp_boundary_response.2,
    sharp_boundary_eb_and_not_reset.1,sharp_boundary_eb_and_not_reset.2⟩

end Mukanov.PaperSpecV40

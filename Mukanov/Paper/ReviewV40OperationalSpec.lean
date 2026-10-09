import Mukanov.Bosonic.SharpPVMStrong
import Mukanov.Bosonic.SharpQuadratureCore
import Mukanov.Bosonic.SpectralInstrument
import Mukanov.Bosonic.SharpBoundaryParameters
import Mukanov.Bosonic.AllRankGaussianClocks

/-! Independent source-facing operational specifications. All-rank exact-zero
statements concern the original actual source partial transpose. The general
positive h_S preparation and quantitative Williamson formula remain distinct. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder ENNReal
namespace Mukanov.PaperSpecV40Operational
open Mukanov.Bosonic Mukanov.Bosonic.FockTraceClass MeasureTheory InnerProductSpace

def OriginalStrongPositionAdditivity : Prop :=
  ∀ (B : ℕ → Set ℝ) (hB : ∀ n, MeasurableSet (B n)),
    Pairwise (fun i j => Disjoint (B i) (B j)) → ∀ x : FockSpace ℕ,
      HasSum (fun n => positionPVM (B n) (hB n) x)
        (positionPVM (⋃ n, B n) (MeasurableSet.iUnion hB) x)

theorem originalStrongPositionAdditivity_checked : OriginalStrongPositionAdditivity :=
  position_pvm_strongly_additive

def OriginalStrongRankOneAdditivity : Prop :=
  ∀ (X : Mat2) (hdX : Matrix.det X=0) (hX : X ≠ 0)
    (B : ℕ → Set (ℝ × ℝ)) (hB : ∀ n, MeasurableSet (B n)),
    Pairwise (fun i j => Disjoint (B i) (B j)) → ∀ x : FockSpace ℕ,
      HasSum (fun n => rankOneJointPVM X hdX hX (B n) (hB n) x)
        (rankOneJointPVM X hdX hX (⋃ n, B n) (MeasurableSet.iUnion hB) x)

theorem originalStrongRankOneAdditivity_checked : OriginalStrongRankOneAdditivity :=
  rank_one_pvm_strongly_additive

def OriginalStrongDerivativeTransport : Prop :=
  ∀ x y : FockSpace ℕ,
    HasDisplacementGeneratorImage (weylAmplitude (positionWeylParameter 1)) x y ↔
      HasDerivAt (fun t : ℝ => positionMultiplierGroup t (positionAnalysis x)) (positionAnalysis y) 0

theorem originalStrongDerivativeTransport_checked : OriginalStrongDerivativeTransport :=
  position_strong_generator_graph

def OriginalStrongDerivativeDomain : Prop :=
  ∀ x : FockSpace ℕ,
    x ∈ displacementGeneratorDomain (weylAmplitude (positionWeylParameter 1)) ↔
      ∃ g : PositionL2, HasDerivAt (fun t : ℝ => positionMultiplierGroup t (positionAnalysis x)) g 0

theorem originalStrongDerivativeDomain_checked : OriginalStrongDerivativeDomain :=
  position_strong_generator_domain

def OriginalRankOneQuadratureCore : Prop :=
  ∀ (X : Mat2) (hd : Matrix.det X=0) (hX : X ≠ 0) (xi : WeylSpace) (z w : ℂ),
    ∃ R : Fin 2 × Fin 2 → FockSpace (ℕ × ℕ),
      (∀ i, HasQuadratureImage i (exponentialProduct z w) (R i)) ∧
      HasDerivAt (fun t : ℝ => fockAmplifyOperator (rankOneMeasurementFourier X hd hX (t • xi))
        (exponentialProduct z w))
        (Complex.I • (((oneWeylPullback X xi) 0:ℂ) • R (0,0) +
          ((oneWeylPullback X xi) 1:ℂ) • R (0,1))) 0

theorem originalRankOneQuadratureCore_checked : OriginalRankOneQuadratureCore :=
  rank_one_pvm_original_quadrature_core

def OriginalSelectiveTraceNormAdditivity : Prop :=
  ∀ (ι κ : Type) (J : FockSpace ι →ₗᵢ[ℂ] RealL2 (FockSpace κ))
    (B : ℕ → Set ℝ) (_hB : ∀ n, MeasurableSet (B n)),
    Pairwise (fun i j => Disjoint (B i) (B j)) → ∀ T : FockTraceClass ι,
      HasSum (fun n => spectralInstrument J (B n) T) (spectralInstrument J (⋃ n, B n) T)

theorem originalSelectiveTraceNormAdditivity_checked : OriginalSelectiveTraceNormAdditivity :=
  fun _ _ => spectral_instrument_countably_additive

def OriginalSelectiveEveryReferencePositivity : Prop :=
  ∀ (out : ℝ → FockSpace ℕ) (hout : Continuous out) (hn : ∀ q, ‖out q‖=1)
    (κ : Type) (B : Set ℝ) (T : FockTraceClass (ℕ × κ)), 0 ≤ T.val →
    let J := preparedSpectralIsometry (positionReferenceIsometry (κ:=κ)) out hout hn
    0 ≤ (spectralInstrument J B T).val

theorem originalSelectiveEveryReferencePositivity_checked : OriginalSelectiveEveryReferencePositivity :=
  sharp_selective_all_reference_positive

def OriginalSharpBoundaryParameters : Prop :=
  ActualGaussianWeylLaw sharpBoundaryChannel (!![(1:ℝ),0;0,0] : Mat2)
    ((1/2:ℝ) • (1 : Mat2)) ∧
  Matrix.det ((1/2:ℝ) • (1 : Mat2))=(1/4:ℝ) ∧
  Matrix.det (!![(1:ℝ),0;0,0] : Mat2)=0 ∧ (!![(1:ℝ),0;0,0] : Mat2) ≠ 0 ∧
  sharpBoundaryChannel.IsEntanglementBreaking ∧ IsDensity sharpBoundaryInput ∧
    sharpBoundaryChannel.map sharpBoundaryInput ≠ sharpBoundaryChannel.map numberVacuum

theorem originalSharpBoundaryParameters_checked : OriginalSharpBoundaryParameters := by
  simpa only [OriginalSharpBoundaryParameters, sharp_boundary_literal_response] using
    sharp_boundary_complete_regression

def OriginalRegularOutputMoments : Prop :=
  ∀ (C : FockChannel ℕ ℕ) (Phi : GaussianChannel1), ActualGaussianWeylLaw C Phi.X Phi.Y →
    Phi.Physical → 0 < Matrix.det Phi.X → 0 < Matrix.det Phi.Y → ∀ (n : ℝ) (hn : 0 < n),
    HasFiniteFockEnergy (C.sourceTMSVOutput n hn).val ∧
      HasFockCovariance (C.sourceTMSVOutput n hn).val 0 (tmsvOutputCovariance Phi.toOneModeGaussianData n)

theorem originalRegularOutputMoments_checked : OriginalRegularOutputMoments :=
  fun C Phi hC hCP ht hd n hn => channel_moment_law_source C Phi.toOneModeGaussianData
    (actual_regular_gaussian_moment_law C Phi hC hCP ht hd) n hn

def OriginalActualRegularizer : Prop :=
  ∀ (C : FockChannel ℕ ℕ) (Phi : GaussianChannel1), ActualGaussianWeylLaw C Phi.X Phi.Y →
    ∀ (eps : ℝ) (he : 0 ≤ eps), ActualGaussianWeylLaw ((isotropicNoiseChannel eps he).comp C)
      Phi.X (Phi.Y+eps • (1 : Mat2))

theorem originalActualRegularizer_checked : OriginalActualRegularizer := actual_gaussian_noise_postprocessing

def OriginalAllRankPositivePTThreshold : Prop :=
  ∀ (C : FockChannel ℕ ℕ) (Phi : GaussianChannel1), ActualGaussianWeylLaw C Phi.X Phi.Y →
    Phi.Physical → ∀ (n : ℝ) (hn : 0 < n), 0 ≤ (C.sourceTMSVOutputPT n hn).val →
      Phi.toOneModeGaussianData.GaussianEBScalar

theorem originalAllRankPositivePTThreshold_checked : OriginalAllRankPositivePTThreshold :=
  actual_gaussian_positive_pt_implies_threshold

def OriginalAllRankEBEquivalence : Prop :=
  ∀ (C : FockChannel ℕ ℕ) (Phi : GaussianChannel1), ActualGaussianWeylLaw C Phi.X Phi.Y →
    Phi.Physical → (C.IsEntanglementBreaking ↔ Phi.toOneModeGaussianData.GaussianEBScalar)

theorem originalAllRankEBEquivalence_checked : OriginalAllRankEBEquivalence := actual_gaussian_eb_iff_scalar

def OriginalAllRankSameSourceZero : Prop :=
  ∀ (C : FockChannel ℕ ℕ) (Phi : GaussianChannel1), ActualGaussianWeylLaw C Phi.X Phi.Y →
    Phi.Physical → ∀ (n : ℝ) (hn : 0 < n),
      Real.log ‖C.sourceTMSVOutputPT n hn‖=0 ↔ C.IsEntanglementBreaking

theorem originalAllRankSameSourceZero_checked : OriginalAllRankSameSourceZero :=
  actual_gaussian_source_log_zero_iff_eb

def OriginalAllRankSameSourcePositivePT : Prop :=
  ∀ (C : FockChannel ℕ ℕ) (Phi : GaussianChannel1), ActualGaussianWeylLaw C Phi.X Phi.Y →
    Phi.Physical → ∀ (n : ℝ) (hn : 0 < n),
      0 ≤ (C.sourceTMSVOutputPT n hn).val ↔ C.IsEntanglementBreaking

theorem originalAllRankSameSourcePositivePT_checked : OriginalAllRankSameSourcePositivePT :=
  actual_gaussian_source_pt_positive_iff_eb

def OriginalAllRankPositiveLogTest : Prop :=
  ∀ (C : FockChannel ℕ ℕ) (Phi : GaussianChannel1), ActualGaussianWeylLaw C Phi.X Phi.Y →
    Phi.Physical → ∀ (n : ℝ) (hn : 0 < n),
      0 < Real.log ‖C.sourceTMSVOutputPT n hn‖ ↔ ¬ C.IsEntanglementBreaking

theorem originalAllRankPositiveLogTest_checked : OriginalAllRankPositiveLogTest :=
  actual_gaussian_source_log_positive_iff_not_eb

def OriginalAllRankExactEventSets : Prop :=
  ∀ (C : ℝ → FockChannel ℕ ℕ) (Phi : ℝ → GaussianChannel1),
    (∀ t, 0 ≤ t → ActualGaussianWeylLaw (C t) (Phi t).X (Phi t).Y) →
    (∀ t, 0 ≤ t → (Phi t).Physical) → ∀ (n : ℝ) (hn : 0 < n),
    {t : ℝ | 0 ≤ t ∧ Real.log ‖(C t).sourceTMSVOutputPT n hn‖=0} =
      {t : ℝ | 0 ≤ t ∧ (C t).IsEntanglementBreaking}

theorem originalAllRankExactEventSets_checked : OriginalAllRankExactEventSets :=
  actual_gaussian_zero_event_sets

def OriginalAllRankExtendedClocks : Prop :=
  ∀ (C : ℝ → FockChannel ℕ ℕ) (Phi : ℝ → GaussianChannel1),
    (∀ t, 0 ≤ t → ActualGaussianWeylLaw (C t) (Phi t).X (Phi t).Y) →
    (∀ t, 0 ≤ t → (Phi t).Physical) → ∀ (n : ℝ) (hn : 0 < n),
    physicalEventClock (fun t => Real.log ‖(C t).sourceTMSVOutputPT n hn‖=0) =
      physicalEventClock (fun t => (C t).IsEntanglementBreaking)

theorem originalAllRankExtendedClocks_checked : OriginalAllRankExtendedClocks :=
  actual_gaussian_exact_zero_clock

end Mukanov.PaperSpecV40Operational

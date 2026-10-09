import Mukanov.Bosonic.OriginalNoiseSplitWeyl
import Mukanov.Bosonic.ZeroResponseGaussian
import Mukanov.Bosonic.HankelEBFirst

/-! Independently stated original-source contracts for the v39 proof unit.
The hypotheses retain the original response, noise, physical times, actual
reference extensions and energy-prepared input. No EB conclusion is an input. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder ENNReal
namespace Mukanov.PaperSpecV39
open Mukanov.Bosonic Mukanov.Bosonic.FockTraceClass MeasureTheory InnerProductSpace

def OriginalCoherentStateWeightedIntegral : Prop :=
  ∀ (F : OnePhaseMatrix) (T : FockTraceClass ℕ),
    Integrable (fun p : ℝ × ℝ => coherentOutcomeWeight p T •
      rankOneOp (linearCoherentOutput F p) (linearCoherentOutput F p)) ∧
      (coherentGaussianChannel F).map T = ∫ p : ℝ × ℝ, coherentOutcomeWeight p T •
        rankOneOp (linearCoherentOutput F p) (linearCoherentOutput F p)

theorem originalCoherentStateWeightedIntegral_checked : OriginalCoherentStateWeightedIntegral :=
  fun F T => coherent_state_weighted_output _ (linear_coherent_output_continuous F)
    (linear_coherent_output_norm F) T

def OriginalNormalizedMeasurement : Prop :=
  ∀ (X Y : Mat2) (hY : Y.PosSemidef) (ht : Matrix.det X ≠ 0)
    (hy : (1+|Matrix.det X|)/2 ≤ Real.sqrt (Matrix.det Y)) (T : FockTraceClass ℕ),
    Integrable (fun p : ℝ × ℝ => originalSplitWeight X Y hY ht hy p T) ∧
      (∫ p : ℝ × ℝ, originalSplitWeight X Y hY ht hy p T)=trace T

theorem originalNormalizedMeasurement_checked : OriginalNormalizedMeasurement := original_split_weights_normalized

def OriginalPositiveMeasurement : Prop :=
  ∀ (X Y : Mat2) (hY : Y.PosSemidef) (ht : Matrix.det X ≠ 0)
    (hy : (1+|Matrix.det X|)/2 ≤ Real.sqrt (Matrix.det Y)) (p : ℝ × ℝ)
    (T : FockTraceClass ℕ), 0 ≤ T.val → 0 ≤ originalSplitWeight X Y hY ht hy p T

theorem originalPositiveMeasurement_checked : OriginalPositiveMeasurement := original_split_weights_positive

def OriginalPreparedDensities : Prop :=
  ∀ (X Y : Mat2) (hY : Y.PosSemidef)
    (hy : (1+|Matrix.det X|)/2 ≤ Real.sqrt (Matrix.det Y)) (p : ℝ × ℝ),
    IsDensity (originalSplitPrepared X Y hY hy p)

theorem originalPreparedDensities_checked : OriginalPreparedDensities := original_split_prepared_density

def OriginalSameChannelIntegral : Prop :=
  ∀ (C : FockChannel ℕ ℕ) (X Y : Mat2) (hC : ActualGaussianWeylLaw C X Y)
    (hY : Y.PosSemidef) (ht : Matrix.det X ≠ 0)
    (hy : (1+|Matrix.det X|)/2 ≤ Real.sqrt (Matrix.det Y)) (T : FockTraceClass ℕ),
    Integrable (fun p : ℝ × ℝ => originalSplitWeight X Y hY ht hy p T • originalSplitPrepared X Y hY hy p) ∧
      C.map T = ∫ p : ℝ × ℝ, originalSplitWeight X Y hY ht hy p T • originalSplitPrepared X Y hY hy p

theorem originalSameChannelIntegral_checked : OriginalSameChannelIntegral := actual_gaussian_original_split_integral

def OriginalEveryReferenceIntegral : Prop :=
  ∀ (C : FockChannel ℕ ℕ) (X Y : Mat2) (hC : ActualGaussianWeylLaw C X Y)
    (hY : Y.PosSemidef) (ht : Matrix.det X ≠ 0)
    (hy : (1+|Matrix.det X|)/2 ≤ Real.sqrt (Matrix.det Y)) (κ : Type) (T : FockTraceClass (ℕ × κ)),
    let A := amplifiedPlaneFrame
      (coherentPlaneFrame (linearCoherentOutput (orientedCoreResponse X))
        (linear_coherent_output_continuous _) (linear_coherent_output_norm _)) κ
    let pre := originalSplitPre X Y hY ht hy
    let post := originalSplitPost X Y hY hy
    Integrable (fun p : ℝ × ℝ => post.tensor κ (planeFrameTerm A p (pre.tensor κ T))) ∧
      C.tensor κ T = ∫ p : ℝ × ℝ, post.tensor κ (planeFrameTerm A p (pre.tensor κ T))

theorem originalEveryReferenceIntegral_checked : OriginalEveryReferenceIntegral :=
  actual_gaussian_original_split_reference_integral

def OriginalPreparedNoiseCharacteristic : Prop :=
  ∀ (X Y : Mat2) (hY : Y.PosSemidef)
    (hy : (1+|Matrix.det X|)/2 ≤ Real.sqrt (Matrix.det Y)) (p : ℝ × ℝ) (xi : WeylSpace),
    fockTrace ((originalSplitPrepared X Y hY hy p).val * weyl xi) =
      Complex.exp ((-oneCovarianceForm ((1+|Matrix.det X|)⁻¹ • Y) xi/2 : ℝ):ℂ) *
        coherentPhase (weylAmplitude (oneWeylPullback (originalSplitOutcomeResponse X Y) xi)) p

theorem originalPreparedNoiseCharacteristic_checked : OriginalPreparedNoiseCharacteristic := original_split_prepared_weyl

def OriginalMeasuredNoiseCharacteristic : Prop :=
  ∀ (C : FockChannel ℕ ℕ) (X Y : Mat2) (_hC : ActualGaussianWeylLaw C X Y)
    (hY : Y.PosSemidef) (ht : Matrix.det X ≠ 0)
    (hy : (1+|Matrix.det X|)/2 ≤ Real.sqrt (Matrix.det Y)) (T : FockTraceClass ℕ) (xi : WeylSpace),
    (∫ p : ℝ × ℝ,
      coherentPhase (weylAmplitude (oneWeylPullback (originalSplitOutcomeResponse X Y) xi)) p *
        originalSplitWeight X Y hY ht hy p T) =
      Complex.exp ((-oneCovarianceForm ((|Matrix.det X|/(1+|Matrix.det X|)) • Y) xi/2 : ℝ):ℂ) *
        fockTrace (T.val * weyl (oneWeylPullback X xi))

theorem originalMeasuredNoiseCharacteristic_checked : OriginalMeasuredNoiseCharacteristic := original_split_measurement_weyl

def OriginalEveryReferenceSeparability : Prop :=
  ∀ (C : FockChannel ℕ ℕ) (X Y : Mat2), ActualGaussianWeylLaw C X Y →
    Y.PosSemidef → Matrix.det X ≠ 0 → (1+|Matrix.det X|)/2 ≤ Real.sqrt (Matrix.det Y) →
    ∀ (κ : Type) (T : FockTraceClass (ℕ × κ)), IsDensity T → IsSeparable (C.tensor κ T)

theorem originalEveryReferenceSeparability_checked : OriginalEveryReferenceSeparability :=
  actual_gaussian_eb_of_invertible_threshold

def OriginalOrientationRespectingImplementation : Prop :=
  ∀ (X Y : Mat2) (_hY : Y.PosSemidef) (_ht : Matrix.det X ≠ 0)
    (_hy : (1+|Matrix.det X|)/2 ≤ Real.sqrt (Matrix.det Y)),
    Matrix.det (positiveNoiseLeft Y)=1 ∧ Matrix.det (orientedInputResponse X Y)=1 ∧
      positiveNoiseLeft Y * orientedCoreResponse X * orientedInputResponse X Y = X

theorem originalOrientationRespectingImplementation_checked : OriginalOrientationRespectingImplementation :=
  fun X Y hY ht hy =>
    ⟨positive_noise_left_det Y hY (eb_threshold_noise_det_positive X Y hy),
      oriented_input_det X Y hY (eb_threshold_noise_det_positive X Y hy) ht,
      oriented_response_reconstruction X Y hY (eb_threshold_noise_det_positive X Y hy) ht⟩

def OriginalEqualityBoundary : Prop :=
  ∀ (C : FockChannel ℕ ℕ) (X Y : Mat2), ActualGaussianWeylLaw C X Y →
    Y.PosSemidef → Matrix.det X ≠ 0 → Real.sqrt (Matrix.det Y)=(1+|Matrix.det X|)/2 →
      C.IsEntanglementBreaking

theorem originalEqualityBoundary_checked : OriginalEqualityBoundary :=
  fun C X Y hC hY ht hy => actual_gaussian_eb_of_invertible_threshold C X Y hC hY ht hy.symm.le

def OriginalZeroResponseReset : Prop :=
  ∀ (C : FockChannel ℕ ℕ) (Y : Mat2), ActualGaussianWeylLaw C 0 Y →
    Y.PosSemidef → 1/2 ≤ Real.sqrt (Matrix.det Y) →
    C.IsEntanglementBreaking ∧ ∀ T : FockTraceClass ℕ, C.map T=trace T • C.map numberVacuum

theorem originalZeroResponseReset_checked : OriginalZeroResponseReset :=
  fun C Y hC hY hy => ⟨actual_zero_gaussian_eb C Y hC hY hy,actual_zero_gaussian_replacer C Y hC⟩

def OriginalQSIActualEBThreshold : Prop :=
  ∀ (mu N : ℝ) (D : Mat2) (hD : D.IsSymm) (hN : 0 ≤ N)
    (hCP : (qsiInfinitesimalCP D).PosSemidef),
    (qsiImplementedChannel mu N D hD hN hCP).IsEntanglementBreaking ↔
      (qsiPatchGaussianData mu N D hD).GaussianEBScalar

theorem originalQSIActualEBThreshold_checked : OriginalQSIActualEBThreshold := qsi_actual_eb_iff_threshold

def OriginalEnergyPreparedExactZero : Prop :=
  ∀ (mu N : ℝ) (D : Mat2) (hD : D.IsSymm) (hm : 0 < mu) (hN : 0 ≤ N)
    (hCP : (qsiInfinitesimalCP D).PosSemidef) (n : ℝ) (hn : 0 < n),
    Real.log ‖(qsiEnergyInputChannel mu N D hD hm hN hCP).sourceTMSVOutputPT n hn‖=0 ↔
      (qsiImplementedChannel mu N D hD hN hCP).IsEntanglementBreaking

theorem originalEnergyPreparedExactZero_checked : OriginalEnergyPreparedExactZero := qsi_energy_log_zero_iff_raw_eb

def OriginalExactPhysicalEventSets : Prop :=
  ∀ (mu : ℝ) (D : Mat2) (hD : D.IsSymm) (hm : 0 < mu)
    (hCP : (qsiInfinitesimalCP D).PosSemidef) (n : ℝ) (hn : 0 < n),
    {N : ℝ | 0 ≤ N ∧ Real.log ‖(qsiEnergyPhysicalFamily mu D hD hm hCP N).sourceTMSVOutputPT n hn‖=0} =
      {N : ℝ | 0 ≤ N ∧ (qsiPhysicalFamily mu D hD hCP N).IsEntanglementBreaking}

theorem originalExactPhysicalEventSets_checked : OriginalExactPhysicalEventSets := qsi_energy_exact_zero_time_set

def OriginalExtendedClockEquivalence : Prop :=
  ∀ (mu : ℝ) (D : Mat2) (hD : D.IsSymm) (hm : 0 < mu)
    (hCP : (qsiInfinitesimalCP D).PosSemidef) (n : ℝ) (hn : 0 < n),
    qsiExactSourceZeroClock mu D hD hCP n hn = qsiActualEBClock mu D hD hCP ∧
      qsiEnergyExactZeroClock mu D hD hm hCP n hn = qsiActualEBClock mu D hD hCP

theorem originalExtendedClockEquivalence_checked : OriginalExtendedClockEquivalence := qsi_exact_zero_clocks_equal

def OriginalEmptyClock : Prop := physicalEventClock (fun _ => False)=⊤

theorem originalEmptyClock_checked : OriginalEmptyClock := physical_empty_event_clock

def OriginalLightFieldFiniteEBClock : Prop :=
  ∀ (mu a b c : ℝ) (_hm : 0 < mu) (_hl : mu < 3/2)
    (hCP : (qsiInfinitesimalCP (qsiDiffusionMatrix a b c)).PosSemidef),
    ∃ T > 0, qsiEBWitness mu a b c T=0 ∧
      qsiActualEBClock mu (qsiDiffusionMatrix a b c) (qsiDiffusionMatrix_isSymm a b c) hCP = ENNReal.ofReal T ∧
      (∀ N (hN : 0 ≤ N), (qsiImplementedChannel mu N (qsiDiffusionMatrix a b c)
        (qsiDiffusionMatrix_isSymm a b c) hN hCP).IsEntanglementBreaking ↔ T ≤ N)

theorem originalLightFieldFiniteEBClock_checked : OriginalLightFieldFiniteEBClock := qsi_actual_finite_transition

def OriginalBothOperationalNonimplications : Prop :=
  let a := qsiShellQQ qsiBenchmarkPhi
  let b := qsiShellQP qsiBenchmarkPhi qsiBenchmarkMomentum
  let c := qsiShellPP qsiBenchmarkMomentum
  let V := qsiStationaryFieldVariance (1/5) a b c
  qsiTrueDiscrepancy (1/5) 1 a b c V (1/10) 15 ≤ (1/1000:ℝ) ∧
    ¬ (qsiHankelImplemented (1/10) (by norm_num)).IsEntanglementBreaking ∧
    (qsiHankelImplemented (3/10) (by norm_num)).IsEntanglementBreaking ∧
    (1/1000:ℝ) < qsiTrueDiscrepancy (1/5) 10 a b c V (3/10) 15

theorem originalBothOperationalNonimplications_checked : OriginalBothOperationalNonimplications :=
  qsi_hankel_both_operational_nonimplications

def OriginalEBFirstEnergyAlignment : Prop :=
  (∃ he : HasFiniteFockEnergy (qsiEnergyPreparedInput (1/5) (by norm_num) 10 (by norm_num)).operator,
    qsiPatchInputEnergy (1/5) (qsiEnergyPreparedInput (1/5) (by norm_num) 10 (by norm_num)) he - (1/10:ℝ)=2) ∧
    (qsiHankelImplemented (3/10) (by norm_num)).IsEntanglementBreaking ∧
    Real.log ‖(qsiHankelEnergyInput (3/10) (by norm_num)).sourceTMSVOutputPT 10 (by norm_num)‖=0

theorem originalEBFirstEnergyAlignment_checked : OriginalEBFirstEnergyAlignment :=
  ⟨qsi_hankel_eb_first_energy_alignment.1,qsi_hankel_actual_eb_at_three_tenths,
    qsi_hankel_eb_first_energy_alignment.2⟩

def OriginalBothActualClockOrderings : Prop :=
  let a := qsiShellQQ qsiBenchmarkPhi
  let b := qsiShellQP qsiBenchmarkPhi qsiBenchmarkMomentum
  let c := qsiShellPP qsiBenchmarkMomentum
  let V := qsiStationaryFieldVariance (1/5) a b c
  qsiSourceAccuracyTime (1/5) 1 a b c V 15 (1/1000) < qsiHankelActualEBClock ∧
    qsiHankelActualEBClock < qsiSourceAccuracyTime (1/5) 10 a b c V 15 (1/1000)

theorem originalBothActualClockOrderings_checked : OriginalBothActualClockOrderings :=
  qsi_hankel_both_actual_clock_orderings

end Mukanov.PaperSpecV39

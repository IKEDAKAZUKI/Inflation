import Mukanov.Bosonic.InvertibleGaussianEB
import Mukanov.Bosonic.ProcessedMeasurePrepare

/-! The original invertible Gaussian noise split as an actual state-weighted
measurement-and-preparation integral, rather than a covariance-only witness. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mukanov.Bosonic
open MeasureTheory InnerProductSpace Filter Topology FockTraceClass
open scoped ENNReal ComplexOrder

def originalSplitPre (X Y : Mat2) (hY : Y.PosSemidef)
    (ht : Matrix.det X ≠ 0) (hy : (1+|Matrix.det X|)/2 ≤ Real.sqrt (Matrix.det Y)) :
    FockChannel ℕ ℕ :=
  (pureLossFockChannel (ebMeasurementTransmission |Matrix.det X| (Real.sqrt (Matrix.det Y)))
    (eb_measurement_transmission_range _ _ (abs_nonneg _) hy).1
    (eb_measurement_transmission_range _ _ (abs_nonneg _) hy).2).comp
      (symplecticOneChannel (orientedInputResponse X Y)
        (oriented_input_det X Y hY (eb_threshold_noise_det_positive X Y hy) ht))

def originalSplitPost (X Y : Mat2) (hY : Y.PosSemidef)
    (hy : (1+|Matrix.det X|)/2 ≤ Real.sqrt (Matrix.det Y)) : FockChannel ℕ ℕ :=
  (symplecticOneChannel (positiveNoiseLeft Y)
    (positive_noise_left_det Y hY (eb_threshold_noise_det_positive X Y hy))).comp
      (gainAmplifier (ebPreparationGain |Matrix.det X| (Real.sqrt (Matrix.det Y)))
        (eb_preparation_gain_lower _ _ (abs_nonneg _) hy))

def originalSplitWeight (X Y : Mat2) (hY : Y.PosSemidef)
    (ht : Matrix.det X ≠ 0) (hy : (1+|Matrix.det X|)/2 ≤ Real.sqrt (Matrix.det Y))
    (p : ℝ × ℝ) : FockTraceClass ℕ →L[ℂ] ℂ :=
  processedCoherentWeight (originalSplitPre X Y hY ht hy) p

def originalSplitPrepared (X Y : Mat2) (hY : Y.PosSemidef)
    (hy : (1+|Matrix.det X|)/2 ≤ Real.sqrt (Matrix.det Y)) (p : ℝ × ℝ) : FockTraceClass ℕ :=
  processedCoherentPreparation (originalSplitPost X Y hY hy)
    (linearCoherentOutput (orientedCoreResponse X)) p

lemma original_split_channel_identity (X Y : Mat2) (hY : Y.PosSemidef)
    (ht : Matrix.det X ≠ 0) (hy : (1+|Matrix.det X|)/2 ≤ Real.sqrt (Matrix.det Y)) :
    invertibleGaussianMeasurePrepare X Y hY ht hy =
      (originalSplitPost X Y hY hy).comp
        ((coherentGaussianChannel (orientedCoreResponse X)).comp (originalSplitPre X Y hY ht hy)) := rfl

/-- Positivity and normalization belong to the same original measurement weights. -/
theorem original_split_weights_normalized (X Y : Mat2) (hY : Y.PosSemidef)
    (ht : Matrix.det X ≠ 0) (hy : (1+|Matrix.det X|)/2 ≤ Real.sqrt (Matrix.det Y))
    (T : FockTraceClass ℕ) :
    Integrable (fun p : ℝ × ℝ => originalSplitWeight X Y hY ht hy p T) ∧
      (∫ p : ℝ × ℝ, originalSplitWeight X Y hY ht hy p T)=trace T :=
  processed_weight_normalization _ T

theorem original_split_weights_positive (X Y : Mat2) (hY : Y.PosSemidef)
    (ht : Matrix.det X ≠ 0) (hy : (1+|Matrix.det X|)/2 ≤ Real.sqrt (Matrix.det Y))
    (p : ℝ × ℝ) (T : FockTraceClass ℕ) (hT : 0 ≤ T.val) :
    0 ≤ originalSplitWeight X Y hY ht hy p T := processed_weight_positive _ p T hT

theorem original_split_prepared_density (X Y : Mat2) (hY : Y.PosSemidef)
    (hy : (1+|Matrix.det X|)/2 ≤ Real.sqrt (Matrix.det Y)) (p : ℝ × ℝ) :
    IsDensity (originalSplitPrepared X Y hY hy p) :=
  processed_preparation_density _ _ (linear_coherent_output_norm _) p

/-- This is equality of the actual output, for every complex trace-class input.
The prepared state and positive normalized weights were constructed above. -/
theorem actual_gaussian_original_split_integral (C : FockChannel ℕ ℕ) (X Y : Mat2)
    (hC : ActualGaussianWeylLaw C X Y) (hY : Y.PosSemidef) (ht : Matrix.det X ≠ 0)
    (hy : (1+|Matrix.det X|)/2 ≤ Real.sqrt (Matrix.det Y)) (T : FockTraceClass ℕ) :
    Integrable (fun p : ℝ × ℝ => originalSplitWeight X Y hY ht hy p T •
      originalSplitPrepared X Y hY hy p) ∧
      C.map T = ∫ p : ℝ × ℝ, originalSplitWeight X Y hY ht hy p T •
        originalSplitPrepared X Y hY hy p := by
  rw [actual_gaussian_eq_invertible_measure_prepare C X Y hC hY ht hy,
    original_split_channel_identity]
  exact processed_coherent_output_integral _ _ _
    (linear_coherent_output_continuous _) (linear_coherent_output_norm _) T

/-- The integral also identifies every reference extension of that same channel. -/
theorem actual_gaussian_original_split_reference_integral (C : FockChannel ℕ ℕ) (X Y : Mat2)
    (hC : ActualGaussianWeylLaw C X Y) (hY : Y.PosSemidef) (ht : Matrix.det X ≠ 0)
    (hy : (1+|Matrix.det X|)/2 ≤ Real.sqrt (Matrix.det Y)) (κ : Type)
    (T : FockTraceClass (ℕ × κ)) :
    let A := amplifiedPlaneFrame
      (coherentPlaneFrame (linearCoherentOutput (orientedCoreResponse X))
        (linear_coherent_output_continuous _) (linear_coherent_output_norm _)) κ
    let pre := originalSplitPre X Y hY ht hy
    let post := originalSplitPost X Y hY hy
    Integrable (fun p : ℝ × ℝ => post.tensor κ (planeFrameTerm A p (pre.tensor κ T))) ∧
      C.tensor κ T = ∫ p : ℝ × ℝ, post.tensor κ (planeFrameTerm A p (pre.tensor κ T)) := by
  rw [actual_gaussian_eq_invertible_measure_prepare C X Y hC hY ht hy,
    original_split_channel_identity]
  exact processed_coherent_reference_integral _ _ _
    (linear_coherent_output_continuous _) (linear_coherent_output_norm _) κ T

end Mukanov.Bosonic

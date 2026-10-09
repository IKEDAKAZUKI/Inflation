import Inflation.Bosonic.InvertibleGaussianEB
import Inflation.Bosonic.ProcessedMeasurePrepare
import Inflation.Bosonic.GaussianPreparedOutcomes

section


/-! The original invertible Gaussian noise split as an actual state-weighted
measurement-and-preparation integral, rather than a covariance-only witness. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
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

end Inflation.Bosonic

end

end

section


/-! The original two noise summands are characteristic laws of the actual
prepared density and actual measurement outcome distribution. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open MeasureTheory InnerProductSpace Filter Topology FockTraceClass
open scoped ENNReal ComplexOrder

def originalPreparedNoise (X Y : Mat2) : Mat2 := (1+|Matrix.det X|)⁻¹ • Y

def originalMeasuredNoise (X Y : Mat2) : Mat2 := (|Matrix.det X|/(1+|Matrix.det X|)) • Y

def originalSplitPostResponse (X Y : Mat2) : Mat2 :=
  positiveNoiseLeft Y *
    (Real.sqrt (ebPreparationGain |Matrix.det X| (Real.sqrt (Matrix.det Y))) • (1 : Mat2))

def originalSplitPostNoise (X Y : Mat2) : Mat2 :=
  positiveNoiseLeft Y *
    (((ebPreparationGain |Matrix.det X| (Real.sqrt (Matrix.det Y))-1)/2) • (1 : Mat2)) *
      Matrix.transpose (positiveNoiseLeft Y)

def originalSplitOutcomeResponse (X Y : Mat2) : Mat2 :=
  originalSplitPostResponse X Y * orientedCoreResponse X

lemma original_noise_split_sum (X Y : Mat2) :
    originalPreparedNoise X Y + originalMeasuredNoise X Y = Y := by
  have hp : 1+|Matrix.det X| ≠ 0 := ne_of_gt (by linarith [abs_nonneg (Matrix.det X)])
  have h : (1+|Matrix.det X|)⁻¹ + |Matrix.det X|/(1+|Matrix.det X|)=1 := by
    field_simp
  rw [originalPreparedNoise,originalMeasuredNoise,← add_smul,h,one_smul]

lemma original_split_post_weyl (X Y : Mat2) (hY : Y.PosSemidef)
    (hy : (1+|Matrix.det X|)/2 ≤ Real.sqrt (Matrix.det Y)) :
    ActualGaussianWeylLaw (originalSplitPost X Y hY hy)
      (originalSplitPostResponse X Y) (originalSplitPostNoise X Y) := by
  have hA := gain_amplifier_actual_gaussian_law
    (ebPreparationGain |Matrix.det X| (Real.sqrt (Matrix.det Y)))
    (eb_preparation_gain_lower _ _ (abs_nonneg _) hy)
  have hL := implemented_unitary_gaussian_law
    (symplecticOneUnitary (positiveNoiseLeft Y)
      (positive_noise_left_det Y hY (eb_threshold_noise_det_positive X Y hy)))
    (positiveNoiseLeft Y)
    (symplectic_one_implements _
      (positive_noise_left_det Y hY (eb_threshold_noise_det_positive X Y hy)))
  simpa only [originalSplitPost,originalSplitPostResponse,originalSplitPostNoise,
    symplecticOneChannel,zero_add] using actual_gaussian_weyl_comp _ _ _ _ _ _ hA hL

lemma original_split_prepared_covariance (X Y : Mat2) (hY : Y.PosSemidef)
    (hy : (1+|Matrix.det X|)/2 ≤ Real.sqrt (Matrix.det Y)) :
    originalSplitPostNoise X Y + originalSplitPostResponse X Y *
      ((1/2:ℝ) • (1 : Mat2)) * Matrix.transpose (originalSplitPostResponse X Y) =
        originalPreparedNoise X Y := by
  unfold originalSplitPostNoise originalSplitPostResponse
  rw [prepared_noise_congruence,
    amplifier_prepared_noise _ (eb_preparation_gain_lower _ _ (abs_nonneg _) hy)]
  have hg : ebPreparationGain |Matrix.det X| (Real.sqrt (Matrix.det Y))-1/2 =
      ebThermalVariance |Matrix.det X| (Real.sqrt (Matrix.det Y)) := by
    simp only [ebPreparationGain,add_sub_cancel_right]
  rw [hg]
  simpa only [Mat2.transpose,originalPreparedNoise] using original_prepared_noise_split X Y hY hy

/-- This covariance belongs to each constructed positive trace-one output,
not to a separately supplied Gaussian-state witness. -/
theorem original_split_prepared_weyl (X Y : Mat2) (hY : Y.PosSemidef)
    (hy : (1+|Matrix.det X|)/2 ≤ Real.sqrt (Matrix.det Y)) (p : ℝ × ℝ) (xi : WeylSpace) :
    fockTrace ((originalSplitPrepared X Y hY hy p).val * weyl xi) =
      Complex.exp ((-oneCovarianceForm (originalPreparedNoise X Y) xi/2 : ℝ):ℂ) *
        coherentPhase (weylAmplitude (oneWeylPullback (originalSplitOutcomeResponse X Y) xi)) p := by
  have h := actual_gaussian_coherent_preparation_weyl (originalSplitPost X Y hY hy)
    (originalSplitPostResponse X Y) (originalSplitPostNoise X Y) (orientedCoreResponse X)
    (original_split_post_weyl X Y hY hy) p xi
  rw [original_split_prepared_covariance X Y hY hy] at h
  exact h

lemma original_split_fourier_integrable (X Y : Mat2) (hY : Y.PosSemidef)
    (ht : Matrix.det X ≠ 0) (hy : (1+|Matrix.det X|)/2 ≤ Real.sqrt (Matrix.det Y))
    (T : FockTraceClass ℕ) (xi : WeylSpace) :
    Integrable (fun p : ℝ × ℝ =>
      coherentPhase (weylAmplitude (oneWeylPullback (originalSplitOutcomeResponse X Y) xi)) p *
        originalSplitWeight X Y hY ht hy p T) := by
  have hw := (original_split_weights_normalized X Y hY ht hy T).1
  apply hw.norm.mono' ((coherent_phase_continuous _).aestronglyMeasurable.mul hw.aestronglyMeasurable)
  filter_upwards [] with p
  simpa only [Pi.mul_apply,norm_mul,coherent_phase_norm,one_mul] using
    (le_refl ‖originalSplitWeight X Y hY ht hy p T‖)

/-- The measurement noise is exactly the manuscript's other summand.
Its Fourier transform is proved for every complex input, with the original
response matrix X and the same state-weighted integral. -/
theorem original_split_measurement_weyl (C : FockChannel ℕ ℕ) (X Y : Mat2)
    (hC : ActualGaussianWeylLaw C X Y) (hY : Y.PosSemidef) (ht : Matrix.det X ≠ 0)
    (hy : (1+|Matrix.det X|)/2 ≤ Real.sqrt (Matrix.det Y))
    (T : FockTraceClass ℕ) (xi : WeylSpace) :
    (∫ p : ℝ × ℝ,
      coherentPhase (weylAmplitude (oneWeylPullback (originalSplitOutcomeResponse X Y) xi)) p *
        originalSplitWeight X Y hY ht hy p T) =
      Complex.exp ((-oneCovarianceForm (originalMeasuredNoise X Y) xi/2 : ℝ):ℂ) *
        fockTrace (T.val * weyl (oneWeylPullback X xi)) := by
  have hI := actual_gaussian_original_split_integral C X Y hC hY ht hy T
  have hout : boundedPairing (weyl xi) (C.map T) =
      Complex.exp ((-oneCovarianceForm (originalPreparedNoise X Y) xi/2 : ℝ):ℂ) *
        (∫ p : ℝ × ℝ,
          coherentPhase (weylAmplitude (oneWeylPullback (originalSplitOutcomeResponse X Y) xi)) p *
            originalSplitWeight X Y hY ht hy p T) := by
    rw [hI.2,← (boundedPairing (weyl xi)).integral_comp_comm hI.1]
    simp only [map_smul,smul_eq_mul]
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with p
    rw [bounded_pairing_apply,trace_cyclic,original_split_prepared_weyl]
    ring
  have he : Complex.exp ((-oneCovarianceForm (originalPreparedNoise X Y) xi/2 : ℝ):ℂ) *
      Complex.exp ((-oneCovarianceForm (originalMeasuredNoise X Y) xi/2 : ℝ):ℂ) =
        Complex.exp ((-oneCovarianceForm Y xi/2 : ℝ):ℂ) := by
    rw [← Complex.exp_add,← Complex.ofReal_add]
    have hsum := congrArg (fun Z : Mat2 => oneCovarianceForm Z xi) (original_noise_split_sum X Y)
    rw [one_covariance_form_add] at hsum
    congr 2
    linarith
  apply mul_left_cancel₀ (Complex.exp_ne_zero ((-oneCovarianceForm (originalPreparedNoise X Y) xi/2 : ℝ):ℂ))
  rw [← mul_assoc,he,← hout]
  simpa only [bounded_pairing_apply,trace_cyclic] using hC T xi

end Inflation.Bosonic

end

end

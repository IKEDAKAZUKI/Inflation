import Inflation.Bosonic.CoherentGaussianChannel
import Inflation.Bosonic.ThermalGaussianPrimitives
import Inflation.Bosonic.MeasurePrepareParameters

/-! Actual thermal measurement and thermal preparation use the same variance
nu=y/(1+t). The outcome matrix can reverse orientation. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open FockTraceClass

lemma isotropic_coherent_noise (F : OnePhaseMatrix) (t : ℝ)
    (hF : F*F.transpose=t • (1 : OnePhaseMatrix)) :
    coherentGaussianNoise F=((1+t)/2) • (1 : OnePhaseMatrix) := by
  simp only [coherentGaussianNoise,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,hF,
    smul_smul,← add_smul]
  congr 1
  ring

def thermalMeasurePrepareCore (F : OnePhaseMatrix) (t y : ℝ) (ht : 0 ≤ t)
    (hy : (1+t)/2 ≤ y) : FockChannel ℕ ℕ :=
  (gainAmplifier (ebPreparationGain t y) (eb_preparation_gain_lower t y ht hy)).comp
    ((coherentGaussianChannel F).comp
      (pureLossFockChannel (ebMeasurementTransmission t y)
        (eb_measurement_transmission_range t y ht hy).1
        (eb_measurement_transmission_range t y ht hy).2))

lemma thermal_core_response_matrix (F : OnePhaseMatrix) (t y : ℝ)
    (ht : 0 ≤ t) (hy : (1+t)/2 ≤ y) :
    (Real.sqrt (ebPreparationGain t y) • (1 : OnePhaseMatrix)) *
      (F*(Real.sqrt (ebMeasurementTransmission t y) • (1 : OnePhaseMatrix))) = F := by
  have h := eb_response_identity t y ht hy
  rw [gain_squeezing_scale _ (eb_preparation_gain_lower t y ht hy)] at h
  simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,Matrix.one_mul,smul_smul]
  rw [h,one_smul]

lemma thermal_core_noise_matrix (F : OnePhaseMatrix) (t y : ℝ)
    (ht : 0 ≤ t) (hy : (1+t)/2 ≤ y) (hF : F*F.transpose=t • (1 : OnePhaseMatrix)) :
    (((ebPreparationGain t y-1)/2) • (1 : OnePhaseMatrix)) +
      (Real.sqrt (ebPreparationGain t y) • (1 : OnePhaseMatrix)) *
        (coherentGaussianNoise F +
          F*(((1-ebMeasurementTransmission t y)/2) • (1 : OnePhaseMatrix))*F.transpose) *
        (Real.sqrt (ebPreparationGain t y) • (1 : OnePhaseMatrix)).transpose =
      y • (1 : OnePhaseMatrix) := by
  rw [isotropic_coherent_noise F t hF]
  simp only [Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,hF,Matrix.transpose_smul,
    Matrix.transpose_one,Matrix.one_mul,smul_smul,← add_smul]
  have hs : (Real.sqrt (ebPreparationGain t y))^2=ebPreparationGain t y :=
    Real.sq_sqrt (eb_preparation_gain_positive t y ht hy).le
  congr 1
  linear_combination (eb_noise_sum t y ht hy)/2 +
    ((1+t)/2 + (1-ebMeasurementTransmission t y)/2*t)*hs

/-- The derived integral channel has the original full complex-input Gaussian law. -/
theorem thermal_measure_prepare_core_weyl (F : OnePhaseMatrix) (t y : ℝ)
    (ht : 0 ≤ t) (hy : (1+t)/2 ≤ y) (hF : F*F.transpose=t • (1 : OnePhaseMatrix)) :
    ActualGaussianWeylLaw (thermalMeasurePrepareCore F t y ht hy) F (y • (1 : OnePhaseMatrix)) := by
  have hpre := pure_loss_actual_gaussian_law (ebMeasurementTransmission t y)
    (eb_measurement_transmission_range t y ht hy).1
    (eb_measurement_transmission_range t y ht hy).2
  have hmid := coherent_gaussian_weyl F
  have hpost := gain_amplifier_actual_gaussian_law (ebPreparationGain t y)
    (eb_preparation_gain_lower t y ht hy)
  have h := actual_gaussian_weyl_comp _ _ _ _ _ _
    (actual_gaussian_weyl_comp _ _ _ _ _ _ hpre hmid) hpost
  rw [thermal_core_response_matrix F t y ht hy,thermal_core_noise_matrix F t y ht hy hF] at h
  exact h

/-- Actual all-reference closed separability follows before covariance identification. -/
theorem thermal_measure_prepare_core_eb (F : OnePhaseMatrix) (t y : ℝ)
    (ht : 0 ≤ t) (hy : (1+t)/2 ≤ y) :
    (thermalMeasurePrepareCore F t y ht hy).IsEntanglementBreaking :=
  FockChannel.eb_postprocessing _ _
    (FockChannel.eb_preprocessing _ _ (coherent_gaussian_entanglement_breaking F))

lemma scalar_response_square (t : ℝ) (ht : 0 ≤ t) :
    (Real.sqrt t • (1 : OnePhaseMatrix)) * (Real.sqrt t • (1 : OnePhaseMatrix)).transpose =
      t • (1 : OnePhaseMatrix) := by
  simp only [Matrix.transpose_smul,Matrix.transpose_one,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.one_mul,smul_smul]
  rw [← pow_two,Real.sq_sqrt ht]

/-- Equality includes all original reference extensions of the canonical channel. -/
theorem canonical_channel_eq_measure_prepare (t y : ℝ) (ht : 0 ≤ t)
    (hcp : |1-t|/2 ≤ y) (hy : (1+t)/2 ≤ y) :
    canonicalLossAmplifier t y ht hcp =
      thermalMeasurePrepareCore (Real.sqrt t • (1 : OnePhaseMatrix)) t y ht hy :=
  actual_gaussian_weyl_unique _ _ _ _ (canonical_loss_amplifier_gaussian_law t y ht hcp)
    (thermal_measure_prepare_core_weyl _ t y ht hy (scalar_response_square t ht))

/-- Scalar EB sufficiency is proved for the same original canonical actual map. -/
theorem canonical_loss_amplifier_eb (t y : ℝ) (ht : 0 ≤ t)
    (hcp : |1-t|/2 ≤ y) (hy : (1+t)/2 ≤ y) :
    (canonicalLossAmplifier t y ht hcp).IsEntanglementBreaking := by
  rw [canonical_channel_eq_measure_prepare t y ht hcp hy]
  exact thermal_measure_prepare_core_eb _ _ _ _ _

end Inflation.Bosonic

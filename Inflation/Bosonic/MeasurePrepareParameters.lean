import Inflation.Bosonic.LossAmplifierParameters

/-! Parameters of the original entanglement-breaking noise split.
The same thermal variance is used for measurement and output preparation. -/
noncomputable section
set_option autoImplicit false
namespace Inflation.Bosonic

def ebThermalVariance (t y : ℝ) : ℝ := y/(1+t)
def ebPreparationGain (t y : ℝ) : ℝ := ebThermalVariance t y+1/2
def ebMeasurementTransmission (t y : ℝ) : ℝ := 1/ebPreparationGain t y

lemma eb_thermal_variance_lower (t y : ℝ) (ht : 0 ≤ t) (hy : (1+t)/2 ≤ y) :
    1/2 ≤ ebThermalVariance t y := by
  exact (le_div_iff₀ (by linarith : 0 < 1+t)).mpr (by linarith)

lemma eb_preparation_gain_lower (t y : ℝ) (ht : 0 ≤ t) (hy : (1+t)/2 ≤ y) :
    1 ≤ ebPreparationGain t y := by
  have h := eb_thermal_variance_lower t y ht hy
  unfold ebPreparationGain
  linarith

lemma eb_preparation_gain_positive (t y : ℝ) (ht : 0 ≤ t) (hy : (1+t)/2 ≤ y) :
    0 < ebPreparationGain t y := lt_of_lt_of_le (by norm_num) (eb_preparation_gain_lower t y ht hy)

lemma eb_measurement_transmission_range (t y : ℝ) (ht : 0 ≤ t) (hy : (1+t)/2 ≤ y) :
    0 ≤ ebMeasurementTransmission t y ∧ ebMeasurementTransmission t y ≤ 1 := by
  have hg := eb_preparation_gain_positive t y ht hy
  exact ⟨(one_div_pos.mpr hg).le,(div_le_one hg).mpr (eb_preparation_gain_lower t y ht hy)⟩

lemma eb_gain_noise_identity (t y : ℝ) (ht : 0 ≤ t) :
    (ebPreparationGain t y-1/2)*(1+t)=y := by
  have h : 1+t ≠ 0 := ne_of_gt (by linarith)
  simp only [ebPreparationGain,ebThermalVariance,add_sub_cancel_right]
  exact div_mul_cancel₀ y h

lemma eb_noise_sum (t y : ℝ) (ht : 0 ≤ t) (hy : (1+t)/2 ≤ y) :
    (ebPreparationGain t y-1)+(1+t)*ebPreparationGain t y+
      (1-ebMeasurementTransmission t y)*t*ebPreparationGain t y=2*y := by
  have hp := eb_preparation_gain_positive t y ht hy
  have he : ebMeasurementTransmission t y * ebPreparationGain t y=1 :=
    one_div_mul_cancel hp.ne'
  have h := eb_gain_noise_identity t y ht
  nlinarith

lemma eb_response_identity (t y : ℝ) (ht : 0 ≤ t) (hy : (1+t)/2 ≤ y) :
    Real.sqrt (ebMeasurementTransmission t y) *
      squeezingScale (gainSqueezingParameter (ebPreparationGain t y)) = 1 := by
  have hg := eb_preparation_gain_lower t y ht hy
  have hp := eb_preparation_gain_positive t y ht hy
  rw [gain_squeezing_scale _ hg,ebMeasurementTransmission,Real.sqrt_div (by norm_num)]
  simp [Real.sqrt_ne_zero'.mpr hp]

end Inflation.Bosonic

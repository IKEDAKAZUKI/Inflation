import Inflation.Bosonic.SharpGaussianCore
import Inflation.Bosonic.ZeroResponseGaussian

/-! Actual Gaussian preparation with the original full-rank noise Y.
The pure boundary is included with amplifier gain exactly one. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open FockTraceClass

def sharpPreparationGain (Y : Mat2) : ℝ := Real.sqrt (Matrix.det Y)+1/2

def sharpPreparationResponse (Y : Mat2) : Mat2 :=
  positiveNoiseLeft Y * (Real.sqrt (sharpPreparationGain Y) • (1 : Mat2))

def sharpPreparationNoise (Y : Mat2) : Mat2 :=
  positiveNoiseLeft Y * (((sharpPreparationGain Y-1)/2) • (1 : Mat2)) * Matrix.transpose (positiveNoiseLeft Y)

lemma sharp_preparation_gain_lower (Y : Mat2) (hy : 1/2 ≤ Real.sqrt (Matrix.det Y)) :
    1 ≤ sharpPreparationGain Y := by unfold sharpPreparationGain; linarith

def sharpGaussianPost (Y : Mat2) (hY : Y.PosSemidef) (hy : 1/2 ≤ Real.sqrt (Matrix.det Y)) :
    FockChannel ℕ ℕ :=
  (symplecticOneChannel (positiveNoiseLeft Y)
    (positive_noise_left_det Y hY (zero_response_noise_det_positive Y hy))).comp
      (gainAmplifier (sharpPreparationGain Y) (sharp_preparation_gain_lower Y hy))

theorem sharp_gaussian_post_weyl (Y : Mat2) (hY : Y.PosSemidef)
    (hy : 1/2 ≤ Real.sqrt (Matrix.det Y)) :
    ActualGaussianWeylLaw (sharpGaussianPost Y hY hy) (sharpPreparationResponse Y) (sharpPreparationNoise Y) := by
  have hA := gain_amplifier_actual_gaussian_law (sharpPreparationGain Y) (sharp_preparation_gain_lower Y hy)
  have hL := implemented_unitary_gaussian_law
    (symplecticOneUnitary (positiveNoiseLeft Y)
      (positive_noise_left_det Y hY (zero_response_noise_det_positive Y hy)))
    (positiveNoiseLeft Y)
    (symplectic_one_implements _ (positive_noise_left_det Y hY (zero_response_noise_det_positive Y hy)))
  simpa only [sharpGaussianPost,sharpPreparationResponse,sharpPreparationNoise,symplecticOneChannel,zero_add]
    using actual_gaussian_weyl_comp _ _ _ _ _ _ hA hL

/-- The covariance belongs to the actual output preparation, at and above the pure boundary. -/
theorem sharp_preparation_covariance (Y : Mat2) (hY : Y.PosSemidef)
    (hy : 1/2 ≤ Real.sqrt (Matrix.det Y)) :
    sharpPreparationNoise Y + sharpPreparationResponse Y * ((1/2:ℝ) • (1 : Mat2)) *
      Matrix.transpose (sharpPreparationResponse Y) = Y := by
  unfold sharpPreparationNoise sharpPreparationResponse
  rw [prepared_noise_congruence,amplifier_prepared_noise _ (sharp_preparation_gain_lower Y hy)]
  simp only [sharpPreparationGain,add_sub_cancel_right]
  simpa only [Mat2.transpose] using positive_noise_reconstruction Y hY (zero_response_noise_det_positive Y hy)

theorem sharp_preparation_response_det (Y : Mat2) (hY : Y.PosSemidef)
    (hy : 1/2 ≤ Real.sqrt (Matrix.det Y)) : Matrix.det (sharpPreparationResponse Y)=sharpPreparationGain Y := by
  rw [sharpPreparationResponse,Matrix.det_mul,positive_noise_left_det Y hY (zero_response_noise_det_positive Y hy),
    one_mul,Matrix.det_smul,Fintype.card_fin,Matrix.det_one,mul_one]
  exact Real.sq_sqrt (by linarith [sharp_preparation_gain_lower Y hy])

theorem sharp_preparation_response_inverse (Y : Mat2) (hY : Y.PosSemidef)
    (hy : 1/2 ≤ Real.sqrt (Matrix.det Y)) :
    sharpPreparationResponse Y * (sharpPreparationResponse Y)⁻¹=1 := by
  apply Matrix.mul_nonsing_inv
  rw [sharp_preparation_response_det Y hY hy]
  exact isUnit_iff_ne_zero.mpr (ne_of_gt (by linarith [sharp_preparation_gain_lower Y hy]))

def compensatedSharpVector (Y : Mat2) (v : Fin 2 → ℝ) : Fin 2 → ℝ :=
  Matrix.mulVec (sharpPreparationResponse Y)⁻¹ v

lemma matrix_mul_column_response (M : Mat2) (v : Fin 2 → ℝ) :
    M * columnResponse v=columnResponse (Matrix.mulVec M v) := by
  ext i j
  by_cases hj : j=0
  · subst j
    simp [Matrix.mul_apply,columnResponse,Matrix.mulVec,dotProduct]
  · simp [Matrix.mul_apply,columnResponse,hj]

/-- Output amplification and symplectic preparation preserve the original response vector. -/
theorem compensated_sharp_response (Y : Mat2) (hY : Y.PosSemidef)
    (hy : 1/2 ≤ Real.sqrt (Matrix.det Y)) (v : Fin 2 → ℝ) :
    sharpPreparationResponse Y * columnResponse (compensatedSharpVector Y v)=columnResponse v := by
  rw [compensatedSharpVector,← matrix_mul_column_response,← mul_assoc,
    sharp_preparation_response_inverse Y hY hy,one_mul]

end Inflation.Bosonic

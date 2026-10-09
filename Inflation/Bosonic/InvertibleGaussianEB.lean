import Inflation.Bosonic.OrientedCanonicalization
import Inflation.Bosonic.SymplecticOneMode

/-! Same-channel EB sufficiency for every invertible one-mode response.
Both determinant signs and the equality boundary of the original noise split
are included. A normalized coherent integral supplies the actual EB map. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open FockTraceClass

def invertibleGaussianMeasurePrepare (X Y : Mat2) (hY : Y.PosSemidef)
    (ht : Matrix.det X ≠ 0) (hy : (1+|Matrix.det X|)/2 ≤ Real.sqrt (Matrix.det Y)) :
    FockChannel ℕ ℕ :=
  (symplecticOneChannel (positiveNoiseLeft Y)
    (positive_noise_left_det Y hY (eb_threshold_noise_det_positive X Y hy))).comp
    ((thermalMeasurePrepareCore (orientedCoreResponse X) |Matrix.det X|
      (Real.sqrt (Matrix.det Y)) (abs_nonneg _) hy).comp
      (symplecticOneChannel (orientedInputResponse X Y)
        (oriented_input_det X Y hY (eb_threshold_noise_det_positive X Y hy) ht)))

theorem invertible_measure_prepare_weyl (X Y : Mat2) (hY : Y.PosSemidef)
    (ht : Matrix.det X ≠ 0) (hy : (1+|Matrix.det X|)/2 ≤ Real.sqrt (Matrix.det Y)) :
    ActualGaussianWeylLaw (invertibleGaussianMeasurePrepare X Y hY ht hy) X Y := by
  let hd := eb_threshold_noise_det_positive X Y hy
  let L := positiveNoiseLeft Y
  let R := orientedInputResponse X Y
  let F := orientedCoreResponse X
  have hL := implemented_unitary_gaussian_law
    (symplecticOneUnitary L (positive_noise_left_det Y hY hd)) L
    (symplectic_one_implements L (positive_noise_left_det Y hY hd))
  have hR := implemented_unitary_gaussian_law
    (symplecticOneUnitary R (oriented_input_det X Y hY hd ht)) R
    (symplectic_one_implements R (oriented_input_det X Y hY hd ht))
  have hF := thermal_measure_prepare_core_weyl F |Matrix.det X|
    (Real.sqrt (Matrix.det Y)) (abs_nonneg _) hy (oriented_response_isotropic X)
  have h := actual_gaussian_weyl_comp _ _ _ _ _ _
    (actual_gaussian_weyl_comp _ _ _ _ _ _ hR hF) hL
  have hx := oriented_response_reconstruction X Y hY hd ht
  have hn := positive_noise_reconstruction Y hY hd
  simp only [Mat2.transpose] at hn
  simpa only [L,R,F,Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add,← mul_assoc,hx,hn,
    invertibleGaussianMeasurePrepare,symplecticOneChannel] using h

/-- Actual output integrals prove all-reference closed separability. -/
theorem invertible_measure_prepare_eb (X Y : Mat2) (hY : Y.PosSemidef)
    (ht : Matrix.det X ≠ 0) (hy : (1+|Matrix.det X|)/2 ≤ Real.sqrt (Matrix.det Y)) :
    (invertibleGaussianMeasurePrepare X Y hY ht hy).IsEntanglementBreaking :=
  FockChannel.eb_postprocessing _ _
    (FockChannel.eb_preprocessing _ _ (thermal_measure_prepare_core_eb _ _ _ _ _))

/-- Every all-input Gaussian channel with these original matrices is the
constructed measurement-and-preparation map, including every reference. -/
theorem actual_gaussian_eq_invertible_measure_prepare
    (C : FockChannel ℕ ℕ) (X Y : Mat2) (hC : ActualGaussianWeylLaw C X Y)
    (hY : Y.PosSemidef) (ht : Matrix.det X ≠ 0)
    (hy : (1+|Matrix.det X|)/2 ≤ Real.sqrt (Matrix.det Y)) :
    C=invertibleGaussianMeasurePrepare X Y hY ht hy :=
  actual_gaussian_weyl_unique _ _ _ _ hC (invertible_measure_prepare_weyl X Y hY ht hy)

/-- No implementer, POVM, output integral or separability premise is supplied. -/
theorem actual_gaussian_eb_of_invertible_threshold
    (C : FockChannel ℕ ℕ) (X Y : Mat2) (hC : ActualGaussianWeylLaw C X Y)
    (hY : Y.PosSemidef) (ht : Matrix.det X ≠ 0)
    (hy : (1+|Matrix.det X|)/2 ≤ Real.sqrt (Matrix.det Y)) : C.IsEntanglementBreaking := by
  rw [actual_gaussian_eq_invertible_measure_prepare C X Y hC hY ht hy]
  exact invertible_measure_prepare_eb _ _ _ _ _

/-- The prepared covariance is exactly Y/(1+|det X|), as in the manuscript. -/
theorem original_prepared_noise_split (X Y : Mat2) (hY : Y.PosSemidef)
    (hy : (1+|Matrix.det X|)/2 ≤ Real.sqrt (Matrix.det Y)) :
    positiveNoiseLeft Y *
      (ebThermalVariance |Matrix.det X| (Real.sqrt (Matrix.det Y)) • (1 : Mat2)) *
      (positiveNoiseLeft Y).transpose = (1+|Matrix.det X|)⁻¹ • Y := by
  have h := positive_noise_reconstruction Y hY (eb_threshold_noise_det_positive X Y hy)
  calc
    _ = (1+|Matrix.det X|)⁻¹ •
        (positiveNoiseLeft Y * (Real.sqrt (Matrix.det Y) • (1 : Mat2)) *
          (positiveNoiseLeft Y).transpose) := by
      simp only [ebThermalVariance,div_eq_mul_inv,Matrix.mul_smul,Matrix.smul_mul,
        Matrix.mul_one,smul_smul]
      congr 1
      ring
    _ = _ := by rw [h]

/-- The measurement contribution retains exactly the manuscript's second summand. -/
theorem original_measured_noise_split (X Y : Mat2) (hY : Y.PosSemidef)
    (hy : (1+|Matrix.det X|)/2 ≤ Real.sqrt (Matrix.det Y)) :
    |Matrix.det X| • (positiveNoiseLeft Y *
      (ebThermalVariance |Matrix.det X| (Real.sqrt (Matrix.det Y)) • (1 : Mat2)) *
      (positiveNoiseLeft Y).transpose) =
      (|Matrix.det X|/(1+|Matrix.det X|)) • Y := by
  rw [original_prepared_noise_split X Y hY hy,smul_smul,div_eq_mul_inv]

end Inflation.Bosonic

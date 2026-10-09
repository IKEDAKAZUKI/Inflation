import Inflation.Bosonic.InvertibleGaussianEB
import Inflation.Bosonic.ThermalPreparation

/-! The genuine rank-zero response is a reset to an actual Gaussian density.
The nonzero rank-one response remains a separate quadrature-measurement case. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open FockTraceClass

lemma zero_response_noise_det_positive (Y : Mat2) (hy : 1/2 ≤ Real.sqrt (Matrix.det Y)) :
    0 < Matrix.det Y := Real.sqrt_pos.mp (lt_of_lt_of_le (by norm_num) hy)

def zeroResponseGaussianChannel (Y : Mat2) (hY : Y.PosSemidef)
    (hy : 1/2 ≤ Real.sqrt (Matrix.det Y)) : FockChannel ℕ ℕ :=
  (symplecticOneChannel (positiveNoiseLeft Y)
    (positive_noise_left_det Y hY (zero_response_noise_det_positive Y hy))).comp
      (canonicalLossAmplifier 0 (Real.sqrt (Matrix.det Y)) (by norm_num) (by simpa using hy))

theorem zero_response_gaussian_weyl (Y : Mat2) (hY : Y.PosSemidef)
    (hy : 1/2 ≤ Real.sqrt (Matrix.det Y)) :
    ActualGaussianWeylLaw (zeroResponseGaussianChannel Y hY hy) 0 Y := by
  have hA := canonical_loss_amplifier_gaussian_law 0 (Real.sqrt (Matrix.det Y))
    (by norm_num) (by simpa using hy)
  have hL := implemented_unitary_gaussian_law
    (symplecticOneUnitary (positiveNoiseLeft Y)
      (positive_noise_left_det Y hY (zero_response_noise_det_positive Y hy)))
    (positiveNoiseLeft Y)
    (symplectic_one_implements _
      (positive_noise_left_det Y hY (zero_response_noise_det_positive Y hy)))
  have h := actual_gaussian_weyl_comp _ _ _ _ _ _ hA hL
  have hn := positive_noise_reconstruction Y hY (zero_response_noise_det_positive Y hy)
  simp only [Mat2.transpose] at hn
  simpa only [zeroResponseGaussianChannel,symplecticOneChannel,Real.sqrt_zero,
    zero_smul,mul_zero,zero_add,hn] using h

/-- The constructed reset is entanglement breaking on every reference. -/
theorem zero_response_gaussian_eb (Y : Mat2) (hY : Y.PosSemidef)
    (hy : 1/2 ≤ Real.sqrt (Matrix.det Y)) :
    (zeroResponseGaussianChannel Y hY hy).IsEntanglementBreaking :=
  FockChannel.eb_postprocessing _ _ (canonical_loss_amplifier_eb 0 _ (by norm_num)
    (by simpa using hy) (by simpa using hy))

theorem actual_zero_gaussian_eq_reset (C : FockChannel ℕ ℕ) (Y : Mat2)
    (hC : ActualGaussianWeylLaw C 0 Y) (hY : Y.PosSemidef)
    (hy : 1/2 ≤ Real.sqrt (Matrix.det Y)) : C=zeroResponseGaussianChannel Y hY hy :=
  actual_gaussian_weyl_unique _ _ _ _ hC (zero_response_gaussian_weyl Y hY hy)

theorem actual_zero_gaussian_eb (C : FockChannel ℕ ℕ) (Y : Mat2)
    (hC : ActualGaussianWeylLaw C 0 Y) (hY : Y.PosSemidef)
    (hy : 1/2 ≤ Real.sqrt (Matrix.det Y)) : C.IsEntanglementBreaking := by
  rw [actual_zero_gaussian_eq_reset C Y hC hY hy]
  exact zero_response_gaussian_eb Y hY hy

lemma zero_response_weyl_parameter (xi : WeylSpace) : oneWeylPullback 0 xi=0 := by
  ext i
  simp [oneWeylPullback]

/-- Every complex input is replaced by its trace times the same actual state. -/
theorem actual_zero_gaussian_replacer (C : FockChannel ℕ ℕ) (Y : Mat2)
    (hC : ActualGaussianWeylLaw C 0 Y) (T : FockTraceClass ℕ) :
    C.map T=trace T • C.map numberVacuum := by
  apply actual_weyl_characteristic_injective
  funext xi
  have hc (S : FockTraceClass ℕ) :
      boundedPairing (weyl xi) (C.map S) =
        Complex.exp ((-oneCovarianceForm Y xi/2 : ℝ):ℂ) * trace S := by
    rw [bounded_pairing_apply,trace_cyclic,hC,zero_response_weyl_parameter]
    have hz : weyl (0 : WeylSpace)=(1 : FockOperator ℕ) := by
      have ha : weylAmplitude (0 : WeylSpace)=0 := by simp [weylAmplitude]
      rw [weyl,ha,displacement_zero]
      rfl
    rw [hz,mul_one]
    rfl
  change fockTrace ((C.map T).val * weyl xi) =
    fockTrace ((trace T • C.map numberVacuum).val * weyl xi)
  rw [← trace_cyclic,← trace_cyclic]
  change boundedPairing (weyl xi) (C.map T)=boundedPairing (weyl xi) (trace T • C.map numberVacuum)
  rw [map_smul,smul_eq_mul,hc,hc,number_vacuum_density.2,mul_one,mul_comm]

end Inflation.Bosonic

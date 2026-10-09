/- Integrated from the review-v7 verified helper. Original SHA256:
ca4535a8843509a737e2ec024be66847ca02f8b4934ab19453cc1c7b56b44421
Matrix statements only; quantum-state/POVM realization is a separate obligation. -/
import Mukanov.Gaussian.MeasurePrepare
import Mukanov.Gaussian.PolynomialWitness
namespace Mukanov.MeasurePrepareMatrices
open scoped ComplexOrder
noncomputable def noiseDefect (Y : Mat2) (a b : ℝ) : CMat2 :=
  (a : ℂ) • complexify2 Y + (Complex.I * (b : ℂ) / 2) • complexify2 Mat2.omega
lemma noiseDefect_hermitian (Y : Mat2) (hY : Y.IsSymm) (a b : ℝ) :
    (noiseDefect Y a b).IsHermitian := by
  rw [Matrix.IsHermitian.ext_iff]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [noiseDefect, complexify2, Mat2.omega, hY.apply 0 1] <;> ring
lemma noiseDefect_det (Y : Mat2) (hY : Y.IsSymm) (a b : ℝ) :
    Matrix.det (noiseDefect Y a b) =
      ((a ^ 2 * Matrix.det Y - b ^ 2 / 4 : ℝ) : ℂ) := by
  rw [Matrix.det_fin_two]
  have hs := hY.apply 0 1
  simp [noiseDefect, complexify2, Mat2.omega, Matrix.det_fin_two] at hs ⊢
  rw [hs]
  ring_nf
  rw [Complex.I_sq]
  norm_num <;> ring
theorem noiseDefect_psd (Y : Mat2) (hY : Y.PosSemidef) (a b : ℝ)
    (ha : 0 ≤ a) (hdet : b ^ 2 ≤ 4 * a ^ 2 * Matrix.det Y) :
    (noiseDefect Y a b).PosSemidef := by
  have hsym : Y.IsSymm := Matrix.isHermitian_iff_isSymm.mp hY.isHermitian
  apply hermitian_fin2_posSemidef_of_trace_det_nonneg _ (noiseDefect_hermitian Y hsym a b)
  · have h0 := hY.diag_nonneg (i := (0 : Fin 2))
    have h1 := hY.diag_nonneg (i := (1 : Fin 2))
    have hp := mul_nonneg ha (add_nonneg h0 h1)
    simpa [noiseDefect, Matrix.trace, Fin.sum_univ_two, complexify2, Mat2.omega, mul_add] using hp
  · rw [noiseDefect_det Y hsym a b]
    apply Complex.zero_le_real.mpr
    nlinarith
lemma eb_det_bound (Phi : GaussianChannel1) (hCP : Phi.Physical)
    (hEB : Phi.toOneModeGaussianData.GaussianEBScalar) :
    (1 + |Phi.toOneModeGaussianData.tau|) ^ 2 ≤ 4 * Matrix.det Phi.Y := by
  have hY := GaussianChannel1.physical_implies_noisePSD Phi hCP
  have h := (abs_half_le_sqrt_iff_polynomial hY.det_nonneg
    (a := 1 + |Phi.toOneModeGaussianData.tau|)).mp
  apply h
  change (1 + |Phi.toOneModeGaussianData.tau|) / 2 ≤
    Real.sqrt (Matrix.det Phi.Y) at hEB
  simpa only [abs_of_nonneg (by positivity :
    0 ≤ 1 + |Phi.toOneModeGaussianData.tau|)] using hEB
theorem preparation_uncertainty_psd (Phi : GaussianChannel1)
    (hCP : Phi.Physical) (hEB : Phi.toOneModeGaussianData.GaussianEBScalar) :
    (complexify2 (preparationNoise Phi.toOneModeGaussianData) +
      (Complex.I / 2) • complexify2 Mat2.omega).PosSemidef := by
  have hY := GaussianChannel1.physical_implies_noisePSD Phi hCP
  have hden : 0 < 1 + |Phi.toOneModeGaussianData.tau| := by positivity
  have hd := eb_det_bound Phi hCP hEB
  have hsq : (1 : ℝ) ^ 2 ≤
      4 * (1 / (1 + |Phi.toOneModeGaussianData.tau|)) ^ 2 * Matrix.det Phi.Y := by
    field_simp
    nlinarith
  have hp := noiseDefect_psd Phi.Y hY
    (1 / (1 + |Phi.toOneModeGaussianData.tau|)) 1 (by positivity) hsq
  simpa [noiseDefect, preparationNoise, complexify2_smul_real] using hp
theorem measurement_uncertainty_psd (Phi : GaussianChannel1)
    (hCP : Phi.Physical) (hEB : Phi.toOneModeGaussianData.GaussianEBScalar) :
    (complexify2 (measurementNoise Phi.toOneModeGaussianData) -
      (Complex.I / 2) • complexify2
        (Phi.X * Mat2.omega * Phi.X.transpose)).PosSemidef := by
  have hY := GaussianChannel1.physical_implies_noisePSD Phi hCP
  have hden : 0 < 1 + |Phi.toOneModeGaussianData.tau| := by positivity
  have hd := eb_det_bound Phi hCP hEB
  have ht := mul_le_mul_of_nonneg_left hd (sq_nonneg Phi.toOneModeGaussianData.tau)
  have hsq : (-Phi.toOneModeGaussianData.tau) ^ 2 ≤
      4 * (|Phi.toOneModeGaussianData.tau| /
        (1 + |Phi.toOneModeGaussianData.tau|)) ^ 2 * Matrix.det Phi.Y := by
    rw [neg_sq, div_pow, sq_abs]
    field_simp
    nlinarith
  have hp := noiseDefect_psd Phi.Y hY
    (|Phi.toOneModeGaussianData.tau| / (1 + |Phi.toOneModeGaussianData.tau|))
    (-Phi.toOneModeGaussianData.tau) (by positivity) hsq
  have hx : Phi.X * Mat2.omega * Phi.X.transpose =
      Phi.toOneModeGaussianData.tau • Mat2.omega := by
    simpa [OneModeGaussianData.tau, Mat2.mul, Mat2.transpose, Mat2.det, Mat2.smul]
      using Mat2.mul_omega_mul_transpose Phi.X
  rw [hx]
  convert hp using 1 <;> ext i j <;>
    simp [noiseDefect, measurementNoise, complexify2, sub_eq_add_neg] <;> ring
end Mukanov.MeasurePrepareMatrices

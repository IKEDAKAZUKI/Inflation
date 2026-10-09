import Mukanov.Gaussian.CompletePositivity
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-! The nonsingular positive-response canonicalization with the actual positive
matrix square root. These are matrix identities, not an assumed metaplectic
implementation. The implementing Hilbert unitaries remain separate objects. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Matrix.Norms.L2Operator MatrixOrder
namespace Mukanov

/-- L = Y^(1/2) / sqrt(y), where y = sqrt(det Y). -/
def positiveNoiseLeft (Y : Mat2) : Mat2 :=
  (Real.sqrt (Real.sqrt (Matrix.det Y)))⁻¹ • CFC.sqrt Y

/-- R = L^(-1) X / sqrt(tau), where tau = det X. -/
def positiveResponseRight (X Y : Mat2) : Mat2 :=
  (Real.sqrt (Matrix.det X))⁻¹ • ((positiveNoiseLeft Y)⁻¹ * X)

lemma positive_noise_sqrt_det (Y : Mat2) (hY : Y.PosSemidef) :
    Matrix.det (CFC.sqrt Y) = Real.sqrt (Matrix.det Y) := by
  simpa using hY.det_sqrt

lemma positive_noise_left_psd (Y : Mat2) : (positiveNoiseLeft Y).PosSemidef := by
  apply Matrix.nonneg_iff_posSemidef.mp
  exact smul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (CFC.sqrt_nonneg Y)

theorem positive_noise_left_det (Y : Mat2) (hY : Y.PosSemidef)
    (hd : 0 < Matrix.det Y) : Matrix.det (positiveNoiseLeft Y) = 1 := by
  have hy : 0 < Real.sqrt (Matrix.det Y) := Real.sqrt_pos.mpr hd
  rw [positiveNoiseLeft, Matrix.det_smul, Fintype.card_fin, inv_pow,
    Real.sq_sqrt hy.le, positive_noise_sqrt_det Y hY, inv_mul_cancel₀ hy.ne']

theorem positive_noise_left_posDef (Y : Mat2) (hY : Y.PosSemidef)
    (hd : 0 < Matrix.det Y) : (positiveNoiseLeft Y).PosDef := by
  apply (positive_noise_left_psd Y).posDef_iff_det_ne_zero.mpr
  rw [positive_noise_left_det Y hY hd]
  norm_num

theorem positive_noise_left_symplectic (Y : Mat2) (hY : Y.PosSemidef)
    (hd : 0 < Matrix.det Y) :
    positiveNoiseLeft Y * Mat2.omega * (positiveNoiseLeft Y).transpose = Mat2.omega := by
  have h := Mat2.mul_omega_mul_transpose (positiveNoiseLeft Y)
  simpa only [Mat2.mul, Mat2.transpose, Mat2.smul, Mat2.det,
    positive_noise_left_det Y hY hd, one_smul] using h

theorem positive_noise_reconstruction (Y : Mat2) (hY : Y.PosSemidef)
    (hd : 0 < Matrix.det Y) :
    positiveNoiseLeft Y * (Real.sqrt (Matrix.det Y) • (1 : Mat2)) *
      (positiveNoiseLeft Y).transpose = Y := by
  have hy : 0 < Real.sqrt (Matrix.det Y) := Real.sqrt_pos.mpr hd
  have hsym : (CFC.sqrt Y).transpose = CFC.sqrt Y :=
    Matrix.isHermitian_iff_isSymm.mp (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Y)).isHermitian
  have hc : Real.sqrt (Matrix.det Y) *
      ((Real.sqrt (Real.sqrt (Matrix.det Y)))⁻¹ * (Real.sqrt (Real.sqrt (Matrix.det Y)))⁻¹) = 1 := by
    rw [← mul_inv, ← pow_two, Real.sq_sqrt hy.le, mul_inv_cancel₀ hy.ne']
  have hLsym : (positiveNoiseLeft Y).transpose = positiveNoiseLeft Y :=
    Matrix.isHermitian_iff_isSymm.mp (positive_noise_left_psd Y).isHermitian
  rw [hLsym]
  simp only [positiveNoiseLeft, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, smul_smul, CFC.sqrt_mul_sqrt_self Y hY.nonneg]
  calc
    _ = (Real.sqrt (Matrix.det Y) *
        ((Real.sqrt (Real.sqrt (Matrix.det Y)))⁻¹ * (Real.sqrt (Real.sqrt (Matrix.det Y)))⁻¹)) • Y := by
      congr 1
      ring
    _ = Y := by rw [hc, one_smul]

theorem positive_response_right_det (X Y : Mat2) (hY : Y.PosSemidef)
    (hd : 0 < Matrix.det Y) (ht : 0 < Matrix.det X) :
    Matrix.det (positiveResponseRight X Y) = 1 := by
  rw [positiveResponseRight, Matrix.det_smul, Fintype.card_fin, inv_pow,
    Real.sq_sqrt ht.le, Matrix.det_mul, Matrix.det_nonsing_inv,
    positive_noise_left_det Y hY hd]
  simp [inv_mul_cancel₀ ht.ne']

theorem positive_response_right_symplectic (X Y : Mat2) (hY : Y.PosSemidef)
    (hd : 0 < Matrix.det Y) (ht : 0 < Matrix.det X) :
    positiveResponseRight X Y * Mat2.omega * (positiveResponseRight X Y).transpose = Mat2.omega := by
  have h := Mat2.mul_omega_mul_transpose (positiveResponseRight X Y)
  simpa only [Mat2.mul, Mat2.transpose, Mat2.smul, Mat2.det,
    positive_response_right_det X Y hY hd ht, one_smul] using h

theorem positive_response_reconstruction (X Y : Mat2) (hY : Y.PosSemidef)
    (hd : 0 < Matrix.det Y) (ht : 0 < Matrix.det X) :
    positiveNoiseLeft Y * (Real.sqrt (Matrix.det X) • (1 : Mat2)) *
      positiveResponseRight X Y = X := by
  have hs : Real.sqrt (Matrix.det X) ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have hi : IsUnit (Matrix.det (positiveNoiseLeft Y)) := by
    rw [positive_noise_left_det Y hY hd]
    exact isUnit_one
  simp only [positiveResponseRight, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, smul_smul, inv_mul_cancel₀ hs, one_smul]
  rw [← mul_assoc, Matrix.mul_nonsing_inv _ hi, one_mul]

end Mukanov

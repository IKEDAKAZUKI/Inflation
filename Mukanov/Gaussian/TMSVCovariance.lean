import Mukanov.Gaussian.Covariance
import Mathlib

namespace Mukanov

/-- `v=n+1/2` in the finite-energy TMSV covariance. -/
noncomputable def tmsvV (n : ℝ) : ℝ := n + 1 / 2

/-- `c=sqrt(n(n+1))` in the finite-energy TMSV covariance. -/
noncomputable def tmsvC (n : ℝ) : ℝ := Real.sqrt (n * (n + 1))

/-- Pauli-Z block appearing in the TMSV covariance. -/
def tmsvZ : Mat2 := Mat2.ofEntries 1 0 0 (-1)

/-- Paper covariance `V_TMSV = [[v I,c Z],[c Z,v I]]` in the same mode-first
phase-space ordering used everywhere else. -/
noncomputable def tmsvCovariance (n : ℝ) : Mat4 :=
  fun i j =>
    if i.1 = j.1 then
      tmsvV n * (1 : Mat2) i.2 j.2
    else
      tmsvC n * tmsvZ i.2 j.2

/-- Exact algebraic identity `c²=v²-1/4` for physical TMSV energy n>=0. -/
theorem tmsvC_sq {n : ℝ} (hn : 0 ≤ n) :
    tmsvC n ^ 2 = tmsvV n ^ 2 - 1 / 4 := by
  have hprod : 0 ≤ n * (n + 1) := mul_nonneg hn (by linarith)
  have hs := Real.sq_sqrt hprod
  unfold tmsvC tmsvV
  nlinarith

/-- Lower reference block `v I + i Ω/2` in the partially transposed TMSV
uncertainty matrix. -/
noncomputable def tmsvReferenceBlock (n : ℝ) : CMat2 :=
  complexify2 (tmsvV n • (1 : Mat2)) +
    (Complex.I / 2) • complexify2 Mat2.omega

/-- Explicit formula appearing in `eq:tmsv_reference_inverse`. -/
noncomputable def tmsvReferenceInverseFormula (n : ℝ) : CMat2 :=
  ((1 : ℂ) / ((tmsvC n ^ 2 : ℝ) : ℂ)) •
    (complexify2 (tmsvV n • (1 : Mat2)) -
      (Complex.I / 2) • complexify2 Mat2.omega)

/-- For strictly positive finite TMSV energy, the manuscript inverse formula
is a left inverse of the reference block. -/
theorem tmsv_reference_inverse_left {n : ℝ} (hn : 0 < n) :
    tmsvReferenceInverseFormula n * tmsvReferenceBlock n = 1 := by
  have hc2 : 0 < tmsvC n ^ 2 := by
    rw [tmsvC_sq hn.le]
    unfold tmsvV
    nlinarith
  have hcne : (((tmsvC n ^ 2 : ℝ) : ℂ)) ≠ 0 := by
    exact_mod_cast (ne_of_gt hc2)
  have hc0 : tmsvC n ≠ 0 := by
    intro hzero
    rw [hzero] at hc2
    norm_num at hc2
  have hc0C : (tmsvC n : ℂ) ≠ 0 := by
    exact_mod_cast hc0
  have hc : tmsvC n ^ 2 = tmsvV n ^ 2 - 1 / 4 := tmsvC_sq hn.le
  have hcC : (tmsvC n : ℂ) ^ 2 = (tmsvV n : ℂ) ^ 2 - 1 / 4 := by
    apply Complex.ext
    · norm_num [pow_two] at hc ⊢
      exact hc
    · norm_num [pow_two]
  ext i j
  fin_cases i <;> fin_cases j
  · simp [tmsvReferenceInverseFormula, tmsvReferenceBlock, complexify2,
      Mat2.omega, Matrix.mul_apply, Fin.sum_univ_two]
    ring_nf
    rw [Complex.I_sq]
    norm_num
    have hbC : (tmsvV n : ℂ) ^ 2 = (tmsvC n : ℂ) ^ 2 + 1 / 4 := by
      rw [hcC]
      ring
    rw [hbC]
    field_simp [hc0C]
    ring
  · simp [tmsvReferenceInverseFormula, tmsvReferenceBlock, complexify2,
      Mat2.omega, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · simp [tmsvReferenceInverseFormula, tmsvReferenceBlock, complexify2,
      Mat2.omega, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · simp [tmsvReferenceInverseFormula, tmsvReferenceBlock, complexify2,
      Mat2.omega, Matrix.mul_apply, Fin.sum_univ_two]
    ring_nf
    rw [Complex.I_sq]
    norm_num
    have hbC : (tmsvV n : ℂ) ^ 2 = (tmsvC n : ℂ) ^ 2 + 1 / 4 := by
      rw [hcC]
      ring
    rw [hbC]
    field_simp [hc0C]
    ring

/-- Exact Appendix formula `(vI+iΩ/2)⁻¹=(vI-iΩ/2)/c²`. -/
theorem tmsv_reference_inverse {n : ℝ} (hn : 0 < n) :
    (tmsvReferenceBlock n)⁻¹ = tmsvReferenceInverseFormula n := by
  exact Matrix.inv_eq_left_inv (tmsv_reference_inverse_left hn)

/-- System diagonal block of `V^Γ+iΩ₄/2` after the Gaussian channel acts
on the system half of the TMSV. -/
noncomputable def tmsvPPTSystemBlock (Φ : OneModeGaussianData) (n : ℝ) : CMat2 :=
  complexify2 (tmsvV n • (Φ.X * Φ.X.transpose) + Φ.Y) +
    (Complex.I / 2) • complexify2 Mat2.omega

/-- Cross block `c X` in the partially transposed uncertainty matrix. -/
noncomputable def tmsvPPTCrossBlock (Φ : OneModeGaussianData) (n : ℝ) : CMat2 :=
  (tmsvC n : ℂ) • complexify2 Φ.X

/-- Schur complement of the strictly positive reference block. -/
noncomputable def tmsvPPTSchur (Φ : OneModeGaussianData) (n : ℝ) : CMat2 :=
  tmsvPPTSystemBlock Φ n -
    tmsvPPTCrossBlock Φ n * (tmsvReferenceBlock n)⁻¹ *
      (tmsvPPTCrossBlock Φ n).conjTranspose

/-- Canonical complex-matrix form of the TMSV system block. -/
theorem tmsvPPTSystemBlock_eq
    (Φ : OneModeGaussianData) (n : ℝ) :
    tmsvPPTSystemBlock Φ n =
      (tmsvV n : ℂ) • (complexify2 Φ.X * (complexify2 Φ.X).transpose) +
        complexify2 Φ.Y + (Complex.I / 2) • complexify2 Mat2.omega := by
  unfold tmsvPPTSystemBlock
  rw [complexify2_add, complexify2_smul_real, complexify2_mul,
    complexify2_transpose]

/-- The TMSV cross block is a scalar multiple of the complexified response. -/
theorem tmsvPPTCrossBlock_eq
    (Φ : OneModeGaussianData) (n : ℝ) :
    tmsvPPTCrossBlock Φ n = (tmsvC n : ℂ) • complexify2 Φ.X := rfl

/-- Conjugate transpose of the TMSV cross block. -/
theorem tmsvPPTCrossBlock_conjTranspose
    (Φ : OneModeGaussianData) (n : ℝ) :
    (tmsvPPTCrossBlock Φ n).conjTranspose =
      (tmsvC n : ℂ) • (complexify2 Φ.X).transpose := by
  rw [tmsvPPTCrossBlock_eq, Matrix.conjTranspose_smul,
    complexify2_conjTranspose, complexify2_transpose]
  simp

/-- Canonical complex-matrix form of the reference inverse formula. -/
theorem tmsvReferenceInverseFormula_eq
    (n : ℝ) :
    tmsvReferenceInverseFormula n =
      ((1 : ℂ) / (tmsvC n : ℂ) ^ 2) •
        ((tmsvV n : ℂ) • (1 : CMat2) -
          (Complex.I / 2) • complexify2 Mat2.omega) := by
  unfold tmsvReferenceInverseFormula
  have hcast : (((tmsvC n ^ 2 : ℝ) : ℂ)) = (tmsvC n : ℂ) ^ 2 := by
    norm_cast
  rw [hcast, complexify2_smul_real, complexify2_one]

/-- Pure matrix algebra behind the TMSV Schur cancellation.  The two
correlation factors cancel the reference-block normalization without any
invertibility assumption on the channel response matrix `X`. -/
private theorem tmsvSchurAlgebra
    (X O Y : CMat2) (c v a : ℂ) (hc : c ≠ 0) :
    (v • (X * X.transpose) + Y) + a • O -
      (c • X) * (((1 : ℂ) / c ^ 2) • (v • (1 : CMat2) - a • O)) *
        (c • X.transpose) =
      Y + a • (O + X * O * X.transpose) := by
  have hcoef : c * (((1 : ℂ) / c ^ 2) * c) = 1 := by
    field_simp [hc]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [hcoef]
  simp only [one_smul]
  have hmiddle :
      X * (v • (1 : CMat2) - a • O) * X.transpose =
        v • (X * X.transpose) - a • (X * O * X.transpose) := by
    simp [Matrix.mul_sub, Matrix.sub_mul, mul_assoc]
  rw [hmiddle]
  module

/-- Appendix equation `eq:tmsv_schur_complement`.  No inverse of `X` is
used, so rank-deficient channels are included. -/
theorem tmsv_ppt_schur_eq_plusDefectMatrix
    (Φ : OneModeGaussianData) {n : ℝ} (hn : 0 < n) :
    tmsvPPTSchur Φ n = plusSymplecticDefectMatrix Φ := by
  have hc2 : 0 < tmsvC n ^ 2 := by
    rw [tmsvC_sq hn.le]
    unfold tmsvV
    nlinarith
  have hc0 : tmsvC n ≠ 0 := by
    intro hzero
    rw [hzero] at hc2
    norm_num at hc2
  have hc0C : (tmsvC n : ℂ) ≠ 0 := by exact_mod_cast hc0
  rw [tmsvPPTSchur, tmsv_reference_inverse hn,
    tmsvPPTSystemBlock_eq, tmsvPPTCrossBlock_conjTranspose,
    tmsvPPTCrossBlock_eq, tmsvReferenceInverseFormula_eq]
  unfold plusSymplecticDefectMatrix
  simp only [Mat2.mul, Mat2.transpose, complexify2_add,
    complexify2_mul, complexify2_transpose]
  exact tmsvSchurAlgebra
    (complexify2 Φ.X) (complexify2 Mat2.omega) (complexify2 Φ.Y)
    (tmsvC n : ℂ) (tmsvV n : ℂ) (Complex.I / 2) hc0C

/-- Sign used for partial transpose on the reference mode: q_R is unchanged
and p_R changes sign. -/
def referencePTSign (i : Phase) : ℝ :=
  if i.1 = 1 ∧ i.2 = 1 then -1 else 1

/-- Covariance-level partial transpose with respect to the reference mode. -/
def partialTransposeReference (V : Mat4) : Mat4 :=
  fun i j => referencePTSign i * V i j * referencePTSign j

end Mukanov
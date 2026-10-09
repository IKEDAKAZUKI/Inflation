import Inflation.Gaussian.Invariants
import Inflation.Gaussian.TwoByTwoPSD
import Mathlib.Analysis.Matrix.Order

namespace Inflation

open scoped ComplexOrder

abbrev CMat2 := Matrix Quad Quad ℂ

def complexify2 (A : Mat2) : CMat2 := fun i j => (A i j : ℂ)

@[simp] theorem complexify2_zero : complexify2 (0 : Mat2) = 0 := by
  ext i j
  simp [complexify2]

@[simp] theorem complexify2_one : complexify2 (1 : Mat2) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [complexify2, Matrix.one_apply, h]

@[simp] theorem complexify2_add (A B : Mat2) :
    complexify2 (A + B) = complexify2 A + complexify2 B := by
  ext i j
  simp [complexify2]

@[simp] theorem complexify2_sub (A B : Mat2) :
    complexify2 (A - B) = complexify2 A - complexify2 B := by
  ext i j
  simp [complexify2]

@[simp] theorem complexify2_mul (A B : Mat2) :
    complexify2 (A * B) = complexify2 A * complexify2 B := by
  ext i j
  simp [complexify2, Matrix.mul_apply, Fin.sum_univ_two]

@[simp] theorem complexify2_transpose (A : Mat2) :
    complexify2 A.transpose = (complexify2 A).transpose := by
  rfl

@[simp] theorem complexify2_conjTranspose (A : Mat2) :
    (complexify2 A).conjTranspose = complexify2 A.transpose := by
  ext i j
  change star (A j i : ℂ) = (A j i : ℂ)
  simp

@[simp] theorem complexify2_smul_real (r : ℝ) (A : Mat2) :
    complexify2 (r • A) = (r : ℂ) • complexify2 A := by
  ext i j
  simp [complexify2]

noncomputable def gaussianCPMatrix (Φ : OneModeGaussianData) : CMat2 :=
  complexify2 Φ.Y +
    (Complex.I / 2) • complexify2
      (Mat2.omega - Mat2.mul (Mat2.mul Φ.X Mat2.omega) (Mat2.transpose Φ.X))

def IsGaussianCP (Φ : OneModeGaussianData) : Prop :=
  (gaussianCPMatrix Φ).PosSemidef

/-- Paper-facing one-mode Gaussian channel data.  Symmetry of the added-noise
matrix is structural; complete positivity is the actual complex PSD condition,
not the scalar determinant threshold by definition. -/
structure GaussianChannel1 extends OneModeGaussianData

namespace GaussianChannel1

def Physical (Φ : GaussianChannel1) : Prop :=
  IsGaussianCP Φ.toOneModeGaussianData

@[simp] theorem physical_iff_cp (Φ : GaussianChannel1) :
    Φ.Physical ↔ IsGaussianCP Φ.toOneModeGaussianData := Iff.rfl

/-- Determinant of the actual complex CP matrix.  Symmetry of `Y` removes the
spurious imaginary antisymmetric contribution. -/
theorem cpMatrix_det_formula (Φ : GaussianChannel1) :
    Matrix.det (gaussianCPMatrix Φ.toOneModeGaussianData) =
      ((Matrix.det Φ.Y -
        ((1 - Φ.toOneModeGaussianData.tau) / 2) ^ 2 : ℝ) : ℂ) := by
  unfold gaussianCPMatrix
  rw [gaussian_cp_defect_scalar]
  rw [Matrix.det_fin_two]
  have hs := Φ.y_symm.apply 0 1
  simp [complexify2, Mat2.omega, Mat2.smul, Matrix.det_fin_two] at hs ⊢
  rw [hs]
  ring_nf
  rw [Complex.I_sq]
  norm_num
  ring

/-- Symmetry of the real noise matrix makes the complex CP matrix Hermitian. -/
theorem cpMatrix_isHermitian (Φ : GaussianChannel1) :
    (gaussianCPMatrix Φ.toOneModeGaussianData).IsHermitian := by
  unfold gaussianCPMatrix
  rw [gaussian_cp_defect_scalar]
  rw [Matrix.IsHermitian.ext_iff]
  intro i j
  fin_cases i <;> fin_cases j
  · simp [complexify2, Mat2.omega, Mat2.smul]
  · have hs := Φ.y_symm.apply 0 1
    simp [complexify2, Mat2.omega, Mat2.smul, hs]
    ring
  · have hs := Φ.y_symm.apply 1 0
    simp [complexify2, Mat2.omega, Mat2.smul, hs]
    ring
  · simp [complexify2, Mat2.omega, Mat2.smul]

/-- Complete positivity forces the real added-noise matrix itself to be
positive semidefinite.  The imaginary symplectic defect drops out on real test
vectors. -/
theorem physical_implies_noisePSD (Φ : GaussianChannel1)
    (hCP : Φ.Physical) : Φ.Y.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · exact Matrix.isHermitian_iff_isSymm.mpr Φ.y_symm
  · intro x
    have hc := hCP.dotProduct_mulVec_nonneg (fun i => (x i : ℂ))
    unfold gaussianCPMatrix at hc
    rw [gaussian_cp_defect_scalar] at hc
    have hre := (Complex.nonneg_iff.mp hc).1
    simpa [complexify2, Mat2.omega, Mat2.smul, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two] using hre

/-- Actual matrix complete positivity implies the familiar one-mode scalar CP
threshold.  The scalar inequality is therefore a derived consequence, not the
definition of physicality. -/
theorem physical_implies_CPScalar (Φ : GaussianChannel1)
    (hCP : Φ.Physical) : Φ.toOneModeGaussianData.CPScalar := by
  have hdetC : 0 ≤ Matrix.det (gaussianCPMatrix Φ.toOneModeGaussianData) :=
    hCP.det_nonneg
  rw [cpMatrix_det_formula Φ] at hdetC
  have hre : 0 ≤ Matrix.det Φ.Y -
      ((1 - Φ.toOneModeGaussianData.tau) / 2) ^ 2 :=
    Complex.zero_le_real.mp hdetC
  have hdetR :
      ((1 - Φ.toOneModeGaussianData.tau) / 2) ^ 2 ≤ Matrix.det Φ.Y :=
    sub_nonneg.mp hre
  unfold OneModeGaussianData.CPScalar OneModeGaussianData.y
  have hYdet : 0 ≤ Matrix.det Φ.Y :=
    (physical_implies_noisePSD Φ hCP).det_nonneg
  apply (Real.le_sqrt (div_nonneg (abs_nonneg _) (by norm_num)) hYdet).2
  calc
    (|1 - Φ.toOneModeGaussianData.tau| / 2) ^ 2
        = ((1 - Φ.toOneModeGaussianData.tau) / 2) ^ 2 := by
            rw [div_pow, div_pow, sq_abs]
    _ ≤ Matrix.det Φ.Y := hdetR

/-- Conversely, for a symmetric positive-semidefinite added-noise matrix,
the scalar one-mode CP threshold implies the actual complex matrix CP
condition.  Together with `physical_implies_CPScalar` this closes the
`CP matrix ↔ scalar threshold` reduction used in the paper. -/
theorem noisePSD_CPScalar_implies_physical
    (Φ : GaussianChannel1)
    (hY : Φ.Y.PosSemidef)
    (hScalar : Φ.toOneModeGaussianData.CPScalar) :
    Φ.Physical := by
  unfold Physical IsGaussianCP
  apply hermitian_fin2_posSemidef_of_trace_det_nonneg
      (gaussianCPMatrix Φ.toOneModeGaussianData)
      (cpMatrix_isHermitian Φ)
  · have h0 := hY.diag_nonneg (i := (0 : Fin 2))
    have h1 := hY.diag_nonneg (i := (1 : Fin 2))
    have hsum : 0 ≤ Φ.Y 0 0 + Φ.Y 1 1 := add_nonneg h0 h1
    simpa [Matrix.trace, Fin.sum_univ_two, gaussianCPMatrix, complexify2, Mat2.omega] using hsum
  · rw [cpMatrix_det_formula Φ]
    unfold OneModeGaussianData.CPScalar OneModeGaussianData.y at hScalar
    have hsquare :
        (|1 - Φ.toOneModeGaussianData.tau| / 2) ^ 2 ≤ Matrix.det Φ.Y :=
      (Real.le_sqrt (div_nonneg (abs_nonneg _) (by norm_num))
        (Φ.toOneModeGaussianData.noiseDetNonneg hY)).mp hScalar
    have hsame :
        ((1 - Φ.toOneModeGaussianData.tau) / 2) ^ 2 =
          (|1 - Φ.toOneModeGaussianData.tau| / 2) ^ 2 := by
      rw [div_pow, div_pow, sq_abs]
    rw [← hsame] at hsquare
    have hre : 0 ≤ Matrix.det Φ.Y -
        ((1 - Φ.toOneModeGaussianData.tau) / 2) ^ 2 := sub_nonneg.mpr hsquare
    exact Complex.zero_le_real.mpr hre

/-- Full one-mode reduction: actual complex matrix CP is equivalent to
`Y ⪰ 0` together with the familiar determinant threshold. -/
theorem physical_iff_noisePSD_and_CPScalar (Φ : GaussianChannel1) :
    Φ.Physical ↔
      Φ.Y.PosSemidef ∧ Φ.toOneModeGaussianData.CPScalar := by
  constructor
  · intro h
    exact ⟨physical_implies_noisePSD Φ h, physical_implies_CPScalar Φ h⟩
  · rintro ⟨hY, hs⟩
    exact noisePSD_CPScalar_implies_physical Φ hY hs

/-- Complete-positivity matrix criterion reduced to the scalar determinant
threshold on the physical noise cone `Y ⪰ 0`. -/
theorem physical_iff_CPScalar_of_noisePSD
    (Φ : GaussianChannel1) (hY : Φ.Y.PosSemidef) :
    Φ.Physical ↔ Φ.toOneModeGaussianData.CPScalar :=
  ⟨physical_implies_CPScalar Φ, noisePSD_CPScalar_implies_physical Φ hY⟩

end GaussianChannel1

noncomputable def plusSymplecticDefectMatrix (Φ : OneModeGaussianData) : CMat2 :=
  complexify2 Φ.Y +
    (Complex.I / 2) • complexify2
      (Mat2.omega + Mat2.mul (Mat2.mul Φ.X Mat2.omega) (Mat2.transpose Φ.X))

theorem gaussianCPMatrix_eq_scalar_defect (Φ : OneModeGaussianData) :
    gaussianCPMatrix Φ =
      complexify2 Φ.Y +
        (Complex.I / 2) • complexify2 (Mat2.smul (1 - Φ.tau) Mat2.omega) := by
  rw [gaussianCPMatrix, gaussian_cp_defect_scalar]

theorem plusSymplecticDefectMatrix_eq_scalar_defect (Φ : OneModeGaussianData) :
    plusSymplecticDefectMatrix Φ =
      complexify2 Φ.Y +
        (Complex.I / 2) • complexify2 (Mat2.smul (1 + Φ.tau) Mat2.omega) := by
  rw [plusSymplecticDefectMatrix, gaussian_eb_defect_scalar]

end Inflation

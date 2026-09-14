import Mukanov.QSI.MatrixSemigroup
import Mukanov.Gaussian.Channel
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

namespace Mukanov

open intervalIntegral

/-- Exact QSI covariance integral
`Y(N)=∫_0^N X(s) D X(s)^T ds`, defined entrywise to avoid imposing an
unrelated global matrix norm. -/
noncomputable def qsiNoise (mu N : ℝ) (D : Mat2) : Mat2 := fun i j =>
  ∫ s in (0 : ℝ)..N,
    (qsiXMatrix mu s * D * (qsiXMatrix mu s).transpose) i j

@[simp] theorem qsiNoise_zero (mu : ℝ) (D : Mat2) :
    qsiNoise mu 0 D = 0 := by
  ext i j
  simp [qsiNoise]


/-- The transported diffusion kernel is symmetric whenever the microscopic
diffusion matrix is symmetric. -/
theorem qsiNoiseKernel_isSymm
    (mu s : ℝ) (D : Mat2) (hD : D.IsSymm) :
    (qsiXMatrix mu s * D * (qsiXMatrix mu s).transpose).IsSymm := by
  unfold Matrix.IsSymm
  ext i j
  have hs := hD.apply
  simp [Mat2.transpose, Matrix.transpose_apply, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hs 0 1, hs 1 0]
  ring

/-- The exact QSI noise integral is therefore a symmetric covariance matrix;
this is derived from `D.IsSymm` rather than supplied as free channel data. -/
theorem qsiNoise_isSymm
    (mu N : ℝ) (D : Mat2) (hD : D.IsSymm) :
    (qsiNoise mu N D).IsSymm := by
  unfold Matrix.IsSymm
  ext i j
  change (∫ s in (0 : ℝ)..N,
      (qsiXMatrix mu s * D * (qsiXMatrix mu s).transpose) j i) =
    ∫ s in (0 : ℝ)..N,
      (qsiXMatrix mu s * D * (qsiXMatrix mu s).transpose) i j
  apply intervalIntegral.integral_congr
  intro s _hs
  exact (qsiNoiseKernel_isSymm mu s D hD).apply i j

/-- QSI Gaussian patch-channel data from the actual response exponential and
noise integral. The determinant nonnegativity is left explicit until the CP
integral theorem is discharged. -/
noncomputable def qsiPatchGaussianData
    (mu N : ℝ) (D : Mat2) (hD : D.IsSymm) : OneModeGaussianData :=
  { X := qsiXMatrix mu N
    Y := qsiNoise mu N D
    y_symm := qsiNoise_isSymm mu N D hD }

end Mukanov
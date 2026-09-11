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

/-- QSI Gaussian patch-channel data from the actual response exponential and
noise integral. The determinant nonnegativity is left explicit until the CP
integral theorem is discharged. -/
noncomputable def qsiPatchGaussianData
    (mu N : ℝ) (D : Mat2)
    (hdet : 0 ≤ Matrix.det (qsiNoise mu N D)) : OneModeGaussianData :=
  { X := qsiXMatrix mu N
    Y := qsiNoise mu N D
    noiseDetNonneg := hdet }

end Mukanov
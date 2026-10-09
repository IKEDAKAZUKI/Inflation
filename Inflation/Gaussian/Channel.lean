import Inflation.Symplectic.Omega
import Inflation.Analysis.RealBounds
import Mathlib.Analysis.Matrix.PosDef

namespace Inflation

/-- One-mode Gaussian channel data.  Symmetry of the added-noise matrix is
structural; positivity is derived from physicality rather than stored as a
determinant-only field. -/
structure OneModeGaussianData where
  X : Mat2
  Y : Mat2
  y_symm : Y.IsSymm

namespace OneModeGaussianData

def tau (Φ : OneModeGaussianData) : ℝ := Mat2.det Φ.X

noncomputable def y (Φ : OneModeGaussianData) : ℝ :=
  Real.sqrt (Mat2.det Φ.Y)

@[simp] theorem y_nonneg (Φ : OneModeGaussianData) : 0 ≤ Φ.y :=
  Real.sqrt_nonneg _

/-- Determinant nonnegativity is a consequence of the genuine noise PSD
condition, not an independent datum. -/
theorem noiseDetNonneg (Φ : OneModeGaussianData)
    (hY : Φ.Y.PosSemidef) : 0 ≤ Mat2.det Φ.Y := by
  simpa [Mat2.det] using hY.det_nonneg
/-- Scalar form of the one-mode Gaussian complete-positivity condition. -/
def CPScalar (Φ : OneModeGaussianData) : Prop :=
  |1 - Φ.tau| / 2 ≤ Φ.y

/-- Scalar form of the one-mode Gaussian entanglement-breaking criterion. -/
def GaussianEBScalar (Φ : OneModeGaussianData) : Prop :=
  (1 + |Φ.tau|) / 2 ≤ Φ.y

/-- The scalar threshold is retained only as a derived invariant criterion. -/
def ScalarPhysical (Φ : OneModeGaussianData) : Prop := Φ.CPScalar

end OneModeGaussianData

end Inflation

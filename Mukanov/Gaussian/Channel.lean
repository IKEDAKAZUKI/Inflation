import Mukanov.Symplectic.Omega
import Mukanov.Basic.RealLemmas

namespace Mukanov

/-- One-mode Gaussian data used throughout the paper.  `noiseDetNonneg`
records the determinant consequence of `Y ⪰ 0`. -/
structure OneModeGaussianData where
  X : Mat2
  Y : Mat2
  noiseDetNonneg : 0 ≤ Mat2.det Y

namespace OneModeGaussianData

def tau (Φ : OneModeGaussianData) : ℝ := Mat2.det Φ.X

noncomputable def y (Φ : OneModeGaussianData) : ℝ := Real.sqrt (Mat2.det Φ.Y)

@[simp] theorem y_nonneg (Φ : OneModeGaussianData) : 0 ≤ Φ.y :=
  Real.sqrt_nonneg _

/-- Scalar form of the one-mode Gaussian complete-positivity condition. -/
def CPScalar (Φ : OneModeGaussianData) : Prop :=
  |1 - Φ.tau| / 2 ≤ Φ.y

/-- Scalar form of the one-mode Gaussian entanglement-breaking criterion. -/
def GaussianEBScalar (Φ : OneModeGaussianData) : Prop :=
  (1 + |Φ.tau|) / 2 ≤ Φ.y

/-- Physical one-mode Gaussian data at the scalar-criterion layer. -/
def Physical (Φ : OneModeGaussianData) : Prop := Φ.CPScalar

end OneModeGaussianData

end Mukanov

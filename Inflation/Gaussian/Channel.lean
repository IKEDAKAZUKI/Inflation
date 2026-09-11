import Inflation.Symplectic.Omega
import Mathlib.LinearAlgebra.Matrix.PosDef

namespace Inflation.Gaussian

open Inflation Matrix

/-- Algebraic data of a one-mode Gaussian covariance map `σ ↦ X σ Xᵀ + Y`. -/
structure Channel1 where
  X : Mat2
  Y : Mat2
  y_symm : Y.IsSymm

/-- Action on covariance matrices. -/
def Channel1.mapCov (Φ : Channel1) (σ : Mat2) : Mat2 :=
  Φ.X * σ * Φ.X.transpose + Φ.Y

/-- Scalar response determinant `τ = det X`. -/
def Channel1.tau (Φ : Channel1) : ℝ := Φ.X.det

/-- Noise determinant. -/
def Channel1.detY (Φ : Channel1) : ℝ := Φ.Y.det

end Inflation.Gaussian

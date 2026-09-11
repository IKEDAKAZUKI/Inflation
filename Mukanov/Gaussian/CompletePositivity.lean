import Mukanov.Gaussian.Invariants
import Mathlib.Analysis.Matrix.Order

namespace Mukanov

open scoped ComplexOrder

abbrev CMat2 := Matrix Quad Quad ℂ

def complexify2 (A : Mat2) : CMat2 := fun i j => (A i j : ℂ)

noncomputable def gaussianCPMatrix (Φ : OneModeGaussianData) : CMat2 :=
  complexify2 Φ.Y +
    (Complex.I / 2) • complexify2
      (Mat2.omega - Mat2.mul (Mat2.mul Φ.X Mat2.omega) (Mat2.transpose Φ.X))

def IsGaussianCP (Φ : OneModeGaussianData) : Prop :=
  (gaussianCPMatrix Φ).PosSemidef

noncomputable def gaussianEBMatrix (Φ : OneModeGaussianData) : CMat2 :=
  complexify2 Φ.Y +
    (Complex.I / 2) • complexify2
      (Mat2.omega + Mat2.mul (Mat2.mul Φ.X Mat2.omega) (Mat2.transpose Φ.X))

theorem gaussianCPMatrix_eq_scalar_defect (Φ : OneModeGaussianData) :
    gaussianCPMatrix Φ =
      complexify2 Φ.Y +
        (Complex.I / 2) • complexify2 (Mat2.smul (1 - Φ.tau) Mat2.omega) := by
  rw [gaussianCPMatrix, gaussian_cp_defect_scalar]

theorem gaussianEBMatrix_eq_scalar_defect (Φ : OneModeGaussianData) :
    gaussianEBMatrix Φ =
      complexify2 Φ.Y +
        (Complex.I / 2) • complexify2 (Mat2.smul (1 + Φ.tau) Mat2.omega) := by
  rw [gaussianEBMatrix, gaussian_eb_defect_scalar]

end Mukanov

import Inflation.Gaussian.Channel
import Mathlib.Tactic

namespace Inflation.Gaussian

open Inflation Inflation.Symplectic Matrix

/-- The antisymmetric CP response defect collapses to the scalar determinant invariant. -/
theorem response_defect_scalar (Φ : Channel1) :
    omega2 - Φ.X * omega2 * Φ.X.transpose = (1 - Φ.tau) • omega2 := by
  rw [mul_omega_mul_transpose]
  ext i j
  simp [Channel1.tau]
  ring

/-- The EB-side antisymmetric combination likewise depends only on `1 + det X`. -/
theorem eb_defect_scalar (Φ : Channel1) :
    omega2 + Φ.X * omega2 * Φ.X.transpose = (1 + Φ.tau) • omega2 := by
  rw [mul_omega_mul_transpose]
  ext i j
  simp [Channel1.tau]
  ring

end Inflation.Gaussian

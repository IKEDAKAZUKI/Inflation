import Inflation.Basic.Matrices
import Mathlib.Tactic

namespace Inflation.Symplectic

open Inflation Matrix

/-- One-mode symplectic form in `(q,p)` ordering. -/
def omega2 : Mat2 := !![0, 1; -1, 0]

/-- Two-mode symplectic form in paper ordering `(q_S,p_S,q_E,p_E)`. -/
def omega4 : Mat4 := fun i j => if i.1 = j.1 then omega2 i.2 j.2 else 0

/-- Paper-level symplecticity convention. -/
def IsSymplectic (S : Mat4) : Prop := S * omega4 * S.transpose = omega4

@[simp] theorem omega2_apply_00 : omega2 0 0 = 0 := by rfl
@[simp] theorem omega2_apply_01 : omega2 0 1 = 1 := by rfl
@[simp] theorem omega2_apply_10 : omega2 1 0 = -1 := by rfl
@[simp] theorem omega2_apply_11 : omega2 1 1 = 0 := by rfl

/-- The basic 2x2 identity used throughout Appendix A. -/
theorem mul_omega_mul_transpose (X : Mat2) :
    X * omega2 * X.transpose = (X.det) • omega2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [omega2, Matrix.mul_apply, Matrix.det_fin_two] <;> ring

end Inflation.Symplectic

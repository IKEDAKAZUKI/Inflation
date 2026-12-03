import Inflation.Symplectic.Indices
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

namespace Inflation

namespace Mat2

def mul (A B : Mat2) : Mat2 := A * B
def transpose (A : Mat2) : Mat2 := Matrix.transpose A
def smul (r : ℝ) (A : Mat2) : Mat2 := r • A
def add (A B : Mat2) : Mat2 := A + B
def det (A : Mat2) : ℝ := Matrix.det A
def trace (A : Mat2) : ℝ := A 0 0 + A 1 1

def omega : Mat2 := !![0, 1; -1, 0]
def one : Mat2 := 1
def ofEntries (a11 a12 a21 a22 : ℝ) : Mat2 := !![a11, a12; a21, a22]

@[simp] theorem transpose_omega : transpose omega = smul (-1) omega := by
  change Matrix.transpose omega = (-1 : ℝ) • omega
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [omega]

/-- The two-dimensional symplectic determinant identity:
`X Ω Xᵀ = (det X) Ω`, with no invertibility assumption. -/
theorem mul_omega_mul_transpose (X : Mat2) :
    mul (mul X omega) (transpose X) = smul (det X) omega := by
  change X * omega * Matrix.transpose X = Matrix.det X • omega
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [omega, Matrix.mul_apply, Matrix.det_fin_two] <;> ring

theorem two_by_two_symplectic_identity (X : Mat2) :
    mul (mul X omega) (transpose X) = smul (det X) omega :=
  mul_omega_mul_transpose X

end Mat2

def omega4 : Mat4 :=
  fun i j => if i.1 = j.1 then Mat2.omega i.2 j.2 else 0

def IsPaperSymplectic (S : Mat4) : Prop :=
  S * omega4 * S.transpose = omega4

def systemBlock (M : Mat4) : Mat2 := fun i j => M (0, i) (0, j)
def environmentBlock (M : Mat4) : Mat2 := fun i j => M (0, i) (1, j)

@[simp] theorem systemBlock_transpose_apply (M : Mat4) (i j : Quad) :
    (systemBlock M).transpose i j = M (0, j) (0, i) := rfl

@[simp] theorem environmentBlock_transpose_apply (M : Mat4) (i j : Quad) :
    (environmentBlock M).transpose i j = M (0, j) (1, i) := rfl

export Mat2 (two_by_two_symplectic_identity)

end Inflation

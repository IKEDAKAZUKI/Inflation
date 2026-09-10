import Mathlib

namespace Mukanov

/-- A concrete real `2 × 2` matrix.  This project-local representation keeps
all one-mode algebra transparent and independent of a choice of index
ordering in `Matrix.J`. -/
@[ext]
structure Mat2 where
  a11 : ℝ
  a12 : ℝ
  a21 : ℝ
  a22 : ℝ
  deriving Repr

namespace Mat2

def mul (A B : Mat2) : Mat2 :=
  ⟨A.a11 * B.a11 + A.a12 * B.a21,
   A.a11 * B.a12 + A.a12 * B.a22,
   A.a21 * B.a11 + A.a22 * B.a21,
   A.a21 * B.a12 + A.a22 * B.a22⟩

def transpose (A : Mat2) : Mat2 := ⟨A.a11, A.a21, A.a12, A.a22⟩

def smul (r : ℝ) (A : Mat2) : Mat2 :=
  ⟨r * A.a11, r * A.a12, r * A.a21, r * A.a22⟩

def det (A : Mat2) : ℝ := A.a11 * A.a22 - A.a12 * A.a21

def omega : Mat2 := ⟨0, 1, -1, 0⟩

def one : Mat2 := ⟨1, 0, 0, 1⟩

@[simp] theorem transpose_omega : transpose omega = smul (-1) omega := by
  ext <;> simp [transpose, omega, smul]

/-- Paper equation `eq:two_by_two_symplectic_identity`:
`X Ω Xᵀ = (det X) Ω`. -/
theorem mul_omega_mul_transpose (X : Mat2) :
    mul (mul X omega) (transpose X) = smul (det X) omega := by
  ext <;> simp [mul, omega, transpose, smul, det] <;> ring

/-- Named paper-facing version of the two-by-two symplectic identity. -/
theorem two_by_two_symplectic_identity (X : Mat2) :
    mul (mul X omega) (transpose X) = smul (det X) omega :=
  mul_omega_mul_transpose X

end Mat2

export Mat2 (two_by_two_symplectic_identity)

end Mukanov

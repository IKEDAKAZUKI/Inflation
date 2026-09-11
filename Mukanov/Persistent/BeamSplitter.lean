import Mukanov.Symplectic.Omega
import Mathlib

namespace Mukanov

@[ext] structure BS4 where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

namespace BS4

def mul (M N : BS4) : BS4 :=
  ⟨M.a * N.a + M.b * N.c,
   M.a * N.b + M.b * N.d,
   M.c * N.a + M.d * N.c,
   M.c * N.b + M.d * N.d⟩
def transpose (M : BS4) : BS4 := ⟨M.a, M.c, M.b, M.d⟩
def neg (M : BS4) : BS4 := ⟨-M.a, -M.b, -M.c, -M.d⟩
def one : BS4 := ⟨1, 0, 0, 1⟩
def kBS : BS4 := ⟨0, 1, -1, 0⟩
noncomputable def rotation (theta : ℝ) : BS4 :=
  ⟨Real.cos theta, Real.sin theta, -Real.sin theta, Real.cos theta⟩

def modeMatrix (M : BS4) : Matrix Mode Mode ℝ :=
  !![M.a, M.b; M.c, M.d]

def toMat4 (M : BS4) : Mat4 :=
  fun i j => if i.2 = j.2 then modeMatrix M i.1 j.1 else 0

def kBS4 : Mat4 := toMat4 kBS

@[simp] theorem kBS_transpose : transpose kBS = neg kBS := by
  ext <;> norm_num [transpose, kBS, neg]

theorem kBS_sq : mul kBS kBS = neg one := by
  ext <;> norm_num [mul, kBS, one, neg]

theorem rotation_add (theta phi : ℝ) :
    rotation (theta + phi) = mul (rotation theta) (rotation phi) := by
  ext <;> simp [rotation, mul, Real.cos_add, Real.sin_add] <;> ring

theorem rotation_pi : rotation Real.pi = neg one := by
  ext <;> simp [rotation, neg, one]

theorem rotation_neg_pi : rotation (-Real.pi) = neg one := by
  ext <;> simp [rotation, neg, one]

theorem rotation_add_pi (theta : ℝ) :
    rotation (theta + Real.pi) = neg (rotation theta) := by
  ext <;> simp [rotation, neg, Real.cos_add, Real.sin_add]

def curvatureDet (M : BS4) : ℝ := M.a ^ 2

theorem curvatureDet_neg (M : BS4) : curvatureDet (neg M) = curvatureDet M := by
  simp [curvatureDet, neg]

theorem curvatureDet_rotation (theta : ℝ) :
    curvatureDet (rotation theta) = Real.cos theta ^ 2 := rfl

@[simp] theorem toMat4_apply_same_quad (M : BS4) (m n : Mode) (q : Quad) :
    toMat4 M (m, q) (n, q) = modeMatrix M m n := by
  simp [toMat4]

@[simp] theorem toMat4_apply_cross_quad (M : BS4) (m n : Mode) (q r : Quad)
    (hqr : q ≠ r) :
    toMat4 M (m, q) (n, r) = 0 := by
  simp [toMat4, hqr]

end BS4
end Mukanov

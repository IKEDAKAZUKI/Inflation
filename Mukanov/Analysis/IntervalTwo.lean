import Mukanov.Analysis.IntervalMatrix

/-! Outward-rounded two-dimensional interval matrices for original finite
source covariances, without an input-coordinate transformation. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mukanov
namespace IntervalTwo

abbrev IMatrix := Fin 2 → Fin 2 → DyadicInterval

def Contains (P : IMatrix) (M : Mat2) : Prop := ∀ i j,(P i j).Contains (M i j)

def mul (P Q : IMatrix) : IMatrix := fun i j =>
  ((P i 0).rmul 128 (Q 0 j)).radd 128 ((P i 1).rmul 128 (Q 1 j))
def transpose (P : IMatrix) : IMatrix := fun i j => P j i
def add (P Q : IMatrix) : IMatrix := fun i j => (P i j).radd 128 (Q i j)
def scale (q : ℚ) (P : IMatrix) : IMatrix := fun i j => (P i j).scale q

def det (P : IMatrix) : DyadicInterval :=
  ((P 0 0).rmul 128 (P 1 1)).sub ((P 0 1).rmul 128 (P 1 0))

theorem mul_sound {P Q : IMatrix} {M A : Mat2} (hP : Contains P M) (hQ : Contains Q A) :
    Contains (mul P Q) (M*A) := by
  intro i j
  have h := DyadicInterval.radd_sound 128 (DyadicInterval.rmul_sound 128 (hP i 0) (hQ 0 j))
    (DyadicInterval.rmul_sound 128 (hP i 1) (hQ 1 j))
  simpa only [mul,Matrix.mul_apply,Fin.sum_univ_two] using h

theorem transpose_sound {P : IMatrix} {M : Mat2} (h : Contains P M) :
    Contains (transpose P) M.transpose := fun i j => h j i

theorem add_sound {P Q : IMatrix} {M A : Mat2} (hP : Contains P M) (hQ : Contains Q A) :
    Contains (add P Q) (M+A) := fun i j => DyadicInterval.radd_sound 128 (hP i j) (hQ i j)

theorem scale_sound (q : ℚ) {P : IMatrix} {M : Mat2} (h : Contains P M) :
    Contains (scale q P) ((q:ℝ) • M) := fun i j => DyadicInterval.scale_sound q (h i j)

theorem det_sound {P : IMatrix} {M : Mat2} (h : Contains P M) :
    (det P).Contains (Matrix.det M) := by
  have hs := DyadicInterval.sub_sound (DyadicInterval.rmul_sound 128 (h 0 0) (h 1 1))
    (DyadicInterval.rmul_sound 128 (h 0 1) (h 1 0))
  simpa only [det,Matrix.det_fin_two] using hs

def block (P : MatrixInterval) (a b : Fin 2) : IMatrix := fun i j => P (a,i) (b,j)

theorem block_sound {P : MatrixInterval} {M : Mat4} (h : P.Contains M) (a b : Fin 2) :
    Contains (block P a b) (fun i j => M (a,i) (b,j)) := fun i j => h (a,i) (b,j)

end IntervalTwo
end Mukanov

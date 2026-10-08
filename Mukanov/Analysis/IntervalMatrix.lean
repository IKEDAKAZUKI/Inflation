import Mukanov.Analysis.DyadicInterval
import Mukanov.Analysis.IntegerMatrixPolynomial

/-! Finite rational interval operations, with outward rounding, interpreted
in the original real matrices and spectral norm. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mukanov
open scoped Matrix.Norms.L2Operator

def DyadicInterval.point (q : ℚ) : DyadicInterval := ⟨q,q⟩

theorem DyadicInterval.point_sound (q : ℚ) : (point q).Contains (q:ℝ) := ⟨le_rfl,le_rfl⟩

def DyadicInterval.add (I J : DyadicInterval) : DyadicInterval := ⟨I.lo+J.lo,I.hi+J.hi⟩

theorem DyadicInterval.add_sound {I J : DyadicInterval} {x y : ℝ}
    (hx : I.Contains x) (hy : J.Contains y) : (I.add J).Contains (x+y) := by
  constructor
  · change ((I.lo+J.lo:ℚ):ℝ) ≤ x+y
    push_cast
    exact add_le_add hx.1 hy.1
  · change x+y ≤ ((I.hi+J.hi:ℚ):ℝ)
    push_cast
    exact add_le_add hx.2 hy.2

def DyadicInterval.neg (I : DyadicInterval) : DyadicInterval := ⟨-I.hi,-I.lo⟩

theorem DyadicInterval.neg_sound {I : DyadicInterval} {x : ℝ}
    (hx : I.Contains x) : I.neg.Contains (-x) := by
  constructor
  · change ((-I.hi:ℚ):ℝ) ≤ -x
    simpa only [Rat.cast_neg] using neg_le_neg hx.2
  · change -x ≤ ((-I.lo:ℚ):ℝ)
    simpa only [Rat.cast_neg] using neg_le_neg hx.1

def DyadicInterval.sub (I J : DyadicInterval) : DyadicInterval := I.add J.neg

theorem DyadicInterval.sub_sound {I J : DyadicInterval} {x y : ℝ}
    (hx : I.Contains x) (hy : J.Contains y) : (I.sub J).Contains (x-y) := by
  simpa only [DyadicInterval.sub,sub_eq_add_neg] using DyadicInterval.add_sound hx (DyadicInterval.neg_sound hy)

def DyadicInterval.scale (q : ℚ) (I : DyadicInterval) : DyadicInterval := (point q).mul I

theorem DyadicInterval.scale_sound (q : ℚ) {I : DyadicInterval} {x : ℝ}
    (hx : I.Contains x) : (I.scale q).Contains ((q:ℝ)*x) :=
  DyadicInterval.mul_sound (DyadicInterval.point_sound q) hx

def DyadicInterval.inflate (e : ℚ) (I : DyadicInterval) : DyadicInterval := ⟨I.lo-e,I.hi+e⟩

theorem DyadicInterval.inflate_sound {I : DyadicInterval} {x y : ℝ} {e : ℚ}
    (hx : I.Contains x) (he : |y-x| ≤ (e:ℝ)) : (I.inflate e).Contains y := by
  constructor
  · change ((I.lo-e:ℚ):ℝ) ≤ y
    push_cast
    linarith [hx.1,(abs_le.mp he).1]
  · change y ≤ ((I.hi+e:ℚ):ℝ)
    push_cast
    linarith [hx.2,(abs_le.mp he).2]

def DyadicInterval.rmul (bits : ℕ) (I J : DyadicInterval) : DyadicInterval := (I.mul J).round bits

def DyadicInterval.radd (bits : ℕ) (I J : DyadicInterval) : DyadicInterval := (I.add J).round bits

theorem DyadicInterval.rmul_sound (bits : ℕ) {I J : DyadicInterval} {x y : ℝ}
    (hx : I.Contains x) (hy : J.Contains y) : (I.rmul bits J).Contains (x*y) :=
  DyadicInterval.round_sound bits (DyadicInterval.mul_sound hx hy)

theorem DyadicInterval.radd_sound (bits : ℕ) {I J : DyadicInterval} {x y : ℝ}
    (hx : I.Contains x) (hy : J.Contains y) : (I.radd bits J).Contains (x+y) :=
  DyadicInterval.round_sound bits (DyadicInterval.add_sound hx hy)

def dyadicPolynomialInterval (bits : ℕ) : List ℤ → DyadicInterval → DyadicInterval
  | [],_ => DyadicInterval.point 0
  | a::p,I => (DyadicInterval.point ((a:ℚ)/2^bits)).radd bits
      (I.rmul bits (dyadicPolynomialInterval bits p I))

theorem dyadic_polynomial_interval_sound (bits : ℕ) (p : List ℤ)
    {I : DyadicInterval} {x : ℝ} (hx : I.Contains x) :
    (dyadicPolynomialInterval bits p I).Contains (integerPolynomial p x/(2:ℝ)^bits) := by
  induction p with
  | nil => simpa only [dyadicPolynomialInterval,integerPolynomial,zero_div,Rat.cast_zero] using DyadicInterval.point_sound 0
  | cons a p ih =>
    have h := DyadicInterval.radd_sound bits
      (DyadicInterval.point_sound ((a:ℚ)/2^bits)) (DyadicInterval.rmul_sound bits hx ih)
    change (dyadicPolynomialInterval bits (a::p) I).Contains _ at h
    have he : (((a:ℚ)/2^bits:ℚ):ℝ)+x*(integerPolynomial p x/(2:ℝ)^bits)=
        integerPolynomial (a::p) x/(2:ℝ)^bits := by simp only [integerPolynomial]; push_cast; ring
    simpa only [he] using h

abbrev MatrixInterval := Phase → Phase → DyadicInterval

def MatrixInterval.Contains (P : MatrixInterval) (M : Mat4) : Prop := ∀ i j,(P i j).Contains (M i j)

def MatrixInterval.transpose (P : MatrixInterval) : MatrixInterval := fun i j => P j i

def MatrixInterval.scale (q : ℚ) (P : MatrixInterval) : MatrixInterval := fun i j => (P i j).scale q

def MatrixInterval.inflate (e : ℚ) (P : MatrixInterval) : MatrixInterval := fun i j => (P i j).inflate e

def MatrixInterval.mul (bits : ℕ) (P Q : MatrixInterval) : MatrixInterval := fun i j =>
  (((P i (0,0)).rmul bits (Q (0,0) j)).radd bits ((P i (0,1)).rmul bits (Q (0,1) j))).radd bits
    (((P i (1,0)).rmul bits (Q (1,0) j)).radd bits ((P i (1,1)).rmul bits (Q (1,1) j)))

theorem MatrixInterval.transpose_sound {P : MatrixInterval} {M : Mat4}
    (h : P.Contains M) : P.transpose.Contains M.transpose := fun i j => h j i

theorem MatrixInterval.scale_sound (q : ℚ) {P : MatrixInterval} {M : Mat4}
    (h : P.Contains M) : (P.scale q).Contains ((q:ℝ) • M) :=
  fun i j => DyadicInterval.scale_sound q (h i j)

theorem MatrixInterval.inflate_sound {P : MatrixInterval} {M F : Mat4} {e : ℚ}
    (h : P.Contains M) (he : ‖F-M‖ ≤ (e:ℝ)) : (P.inflate e).Contains F :=
  fun i j => DyadicInterval.inflate_sound (h i j) (matrix_entry_error_bound F M he i j)

theorem MatrixInterval.mul_sound (bits : ℕ) {P Q : MatrixInterval} {M N : Mat4}
    (hP : P.Contains M) (hQ : Q.Contains N) : (P.mul bits Q).Contains (M*N) := by
  intro i j
  have h := DyadicInterval.radd_sound bits
    (DyadicInterval.radd_sound bits (DyadicInterval.rmul_sound bits (hP i (0,0)) (hQ (0,0) j))
      (DyadicInterval.rmul_sound bits (hP i (0,1)) (hQ (0,1) j)))
    (DyadicInterval.radd_sound bits (DyadicInterval.rmul_sound bits (hP i (1,0)) (hQ (1,0) j))
      (DyadicInterval.rmul_sound bits (hP i (1,1)) (hQ (1,1) j)))
  simpa only [MatrixInterval.mul,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two] using h

/-- Determinants of the actual system and entropy principal blocks. -/
def MatrixInterval.blockDet (bits : ℕ) (mode : Fin 2) (P : MatrixInterval) : DyadicInterval :=
  ((P (mode,0) (mode,0)).rmul bits (P (mode,1) (mode,1))).sub
    ((P (mode,0) (mode,1)).rmul bits (P (mode,1) (mode,0)))

theorem MatrixInterval.blockDet_sound (bits : ℕ) (mode : Fin 2)
    {P : MatrixInterval} {M : Mat4} (h : P.Contains M) :
    (P.blockDet bits mode).Contains
      (M (mode,0) (mode,0)*M (mode,1) (mode,1)-M (mode,0) (mode,1)*M (mode,1) (mode,0)) :=
  DyadicInterval.sub_sound
    (DyadicInterval.rmul_sound bits (h (mode,0) (mode,0)) (h (mode,1) (mode,1)))
    (DyadicInterval.rmul_sound bits (h (mode,0) (mode,1)) (h (mode,1) (mode,0)))

end Mukanov

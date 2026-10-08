import Mukanov.Analysis.IntegerIntervalPolynomial
import Mukanov.FiniteTurn.SignAlgebra

/-! Polynomial interval expressions for the original matrix observables.
Their soundness is pointwise in real matrix entries and retains the same
normalized time throughout all products. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mukanov
namespace IntegerPolynomialMatrix
open IntegerIntervalPolynomial

abbrev PMatrix := Phase → Phase → Poly
abbrev IMatrix := Phase → Phase → IntegerInterval.Interval
def MatrixContains (P : IMatrix) (M : Mat4) : Prop := ∀ i j,(P i j).Contains (M i j)

def ContainsAt (P : PMatrix) (u : ℝ) (M : Mat4) : Prop :=
  ∀ i j,IntegerIntervalPolynomial.ContainsAt (P i j) u (M i j)

def sum4 (a b c d : Poly) : Poly := add (add a b) (add c d)

theorem sum4_contains (a b c d : Poly) {u x y z w : ℝ}
    (ha : IntegerIntervalPolynomial.ContainsAt a u x) (hb : IntegerIntervalPolynomial.ContainsAt b u y)
    (hc : IntegerIntervalPolynomial.ContainsAt c u z) (hd : IntegerIntervalPolynomial.ContainsAt d u w) :
    IntegerIntervalPolynomial.ContainsAt (sum4 a b c d) u (x+y+(z+w)) :=
  add_contains _ _ (add_contains _ _ ha hb) (add_contains _ _ hc hd)

def right (P : PMatrix) (B : IMatrix) : PMatrix := fun i j =>
  sum4 (scale (B (0,0) j) (P i (0,0))) (scale (B (0,1) j) (P i (0,1)))
    (scale (B (1,0) j) (P i (1,0))) (scale (B (1,1) j) (P i (1,1)))

theorem right_contains {P : PMatrix} {B : IMatrix} {u : ℝ} {M A : Mat4}
    (hP : ContainsAt P u M) (hB : MatrixContains B A) : ContainsAt (right P B) u (M*A) := by
  intro i j
  have h := sum4_contains _ _ _ _
    (scale_contains _ _ (hB (0,0) j) (hP i (0,0)))
    (scale_contains _ _ (hB (0,1) j) (hP i (0,1)))
    (scale_contains _ _ (hB (1,0) j) (hP i (1,0)))
    (scale_contains _ _ (hB (1,1) j) (hP i (1,1)))
  simpa only [right,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two,mul_comm] using h

def dotRows (P : PMatrix) (i j : Phase) : Poly :=
  sum4 (mul (P i (0,0)) (P j (0,0))) (mul (P i (0,1)) (P j (0,1)))
    (mul (P i (1,0)) (P j (1,0))) (mul (P i (1,1)) (P j (1,1)))

theorem dotRows_contains {P : PMatrix} {u : ℝ} {M : Mat4} (hP : ContainsAt P u M) (i j : Phase) :
    IntegerIntervalPolynomial.ContainsAt (dotRows P i j) u ((M*M.transpose) i j) := by
  have h := sum4_contains _ _ _ _
    (mul_contains _ _ (hP i (0,0)) (hP j (0,0)))
    (mul_contains _ _ (hP i (0,1)) (hP j (0,1)))
    (mul_contains _ _ (hP i (1,0)) (hP j (1,0)))
    (mul_contains _ _ (hP i (1,1)) (hP j (1,1)))
  simpa only [dotRows,Matrix.mul_apply,Matrix.transpose_apply,Fintype.sum_prod_type,Fin.sum_univ_two] using h

def vacuumEntry (P : PMatrix) (i j : Phase) : Poly :=
  scale (IntegerInterval.ofDyadic (DyadicInterval.point (1/2))) (dotRows P i j)

theorem vacuumEntry_contains {P : PMatrix} {u : ℝ} {M : Mat4} (hP : ContainsAt P u M) (i j : Phase) :
    IntegerIntervalPolynomial.ContainsAt (vacuumEntry P i j) u (symplecticVacuumCovariance M i j) := by
  have h := scale_contains _ _ (IntegerInterval.of_dyadic_sound (DyadicInterval.point_sound (1/2))) (dotRows_contains hP i j)
  simpa only [vacuumEntry,symplecticVacuumCovariance,Matrix.smul_apply,smul_eq_mul,
    Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using h

def correlation (P : PMatrix) : Poly :=
  sub (mul (vacuumEntry P (0,0) (0,1)) (vacuumEntry P (0,1) (1,0)))
    (mul (vacuumEntry P (0,1) (0,1)) (vacuumEntry P (0,0) (1,0)))

theorem correlation_contains {P : PMatrix} {u : ℝ} {M : Mat4} (hP : ContainsAt P u M) :
    IntegerIntervalPolynomial.ContainsAt (correlation P) u (curvatureCorrelationFactor (symplecticVacuumCovariance M)) :=
  sub_contains _ _
    (mul_contains _ _ (vacuumEntry_contains hP (0,0) (0,1)) (vacuumEntry_contains hP (0,1) (1,0)))
    (mul_contains _ _ (vacuumEntry_contains hP (0,1) (0,1)) (vacuumEntry_contains hP (0,0) (1,0)))

def response (P : PMatrix) : Poly :=
  sub (mul (P (0,0) (0,0)) (P (0,1) (0,1))) (mul (P (0,0) (0,1)) (P (0,1) (0,0)))

theorem response_contains {P : PMatrix} {u : ℝ} {M : Mat4} (hP : ContainsAt P u M) :
    IntegerIntervalPolynomial.ContainsAt (response P) u (Matrix.det (systemBlock M)) := by
  have h := sub_contains _ _
    (mul_contains _ _ (hP (0,0) (0,0)) (hP (0,1) (0,1)))
    (mul_contains _ _ (hP (0,0) (0,1)) (hP (0,1) (0,0)))
  simpa only [response,Matrix.det_fin_two,systemBlock] using h

end IntegerPolynomialMatrix
end Mukanov

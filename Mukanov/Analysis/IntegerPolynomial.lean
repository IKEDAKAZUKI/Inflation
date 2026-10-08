import Mathlib

/-! Finite integer polynomials with kernel-checkable coefficient arithmetic.
The external generator supplies candidates. These lemmas establish their
meaning on the entire normalized cell. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mukanov

/-- Coefficients in increasing degree, evaluated by Horner's rule. -/
def integerPolynomial : List ℤ → ℝ → ℝ
  | [], _ => 0
  | a::c, x => (a:ℝ)+x*integerPolynomial c x

def integerPolyAdd : List ℤ → List ℤ → List ℤ
  | [],d => d
  | c,[] => c
  | a::c,b::d => (a+b)::integerPolyAdd c d

def integerPolyScale (a : ℤ) (c : List ℤ) : List ℤ := c.map (fun b => a*b)

def integerPolyMul : List ℤ → List ℤ → List ℤ
  | [],_ => []
  | a::c,d => integerPolyAdd (integerPolyScale a d) (0::integerPolyMul c d)

def integerPolyDeriv : List ℤ → List ℤ
  | [] => []
  | _::c => integerPolyAdd c (0::integerPolyDeriv c)

def integerPolyBound (c : List ℤ) : ℤ := (c.map abs).sum

theorem integer_polynomial_add (c d : List ℤ) (x : ℝ) :
    integerPolynomial (integerPolyAdd c d) x=
      integerPolynomial c x+integerPolynomial d x := by
  induction c generalizing d with
  | nil => simp [integerPolyAdd,integerPolynomial]
  | cons a c ih =>
    cases d with
    | nil => simp [integerPolyAdd,integerPolynomial]
    | cons b d => simp [integerPolyAdd,integerPolynomial,ih]; ring

theorem integer_polynomial_scale (a : ℤ) (c : List ℤ) (x : ℝ) :
    integerPolynomial (integerPolyScale a c) x=(a:ℝ)*integerPolynomial c x := by
  induction c with
  | nil => simp [integerPolyScale,integerPolynomial]
  | cons b c ih =>
    simp only [integerPolyScale,List.map_cons,integerPolynomial,Int.cast_mul]
    change _+(x*integerPolynomial (integerPolyScale a c) x)=_
    rw [ih]
    ring

theorem integer_polynomial_mul (c d : List ℤ) (x : ℝ) :
    integerPolynomial (integerPolyMul c d) x=
      integerPolynomial c x*integerPolynomial d x := by
  induction c with
  | nil => simp [integerPolyMul,integerPolynomial]
  | cons a c ih =>
    simp only [integerPolyMul,integer_polynomial_add,integer_polynomial_scale,
      integerPolynomial,Int.cast_zero,zero_add,ih]
    ring

theorem integer_polynomial_derivative (c : List ℤ) (x : ℝ) :
    HasDerivAt (integerPolynomial c) (integerPolynomial (integerPolyDeriv c) x) x := by
  induction c with
  | nil => simpa only [integerPolynomial,integerPolyDeriv] using hasDerivAt_const x (0:ℝ)
  | cons a c ih =>
    have h := ((hasDerivAt_id x).mul ih).const_add (a:ℝ)
    simpa only [integerPolyDeriv,integer_polynomial_add,integerPolynomial,
      Int.cast_zero,zero_add,one_mul,Pi.mul_apply,id_eq] using h

theorem integer_poly_bound_nonnegative (c : List ℤ) : 0 ≤ integerPolyBound c := by
  exact List.sum_nonneg (fun x hx => by obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx; exact abs_nonneg a)

theorem integer_polynomial_bound (c : List ℤ) {x : ℝ} (hx : |x| ≤ 1) :
    |integerPolynomial c x| ≤ (integerPolyBound c:ℝ) := by
  induction c with
  | nil => simp [integerPolynomial,integerPolyBound]
  | cons a c ih =>
    have hn : (0:ℝ) ≤ (integerPolyBound c:ℝ) := by exact_mod_cast integer_poly_bound_nonnegative c
    calc
      _ ≤ |(a:ℝ)|+|x*integerPolynomial c x| := abs_add_le _ _
      _ = |(a:ℝ)|+|x| * |integerPolynomial c x| := by rw [abs_mul]
      _ ≤ |(a:ℝ)|+1*(integerPolyBound c:ℝ) :=
        add_le_add le_rfl (mul_le_mul hx ih (abs_nonneg _) (by norm_num))
      _ = _ := by simp [integerPolyBound]

theorem integer_polynomial_cell_bound (c : List ℤ) {a b t bound : ℝ}
    (hab : a<b) (ht : t ∈ Set.Icc a b) (hc : (integerPolyBound c:ℝ) ≤ bound) :
    |integerPolynomial c ((t-a)/(b-a))| ≤ bound := by
  apply (integer_polynomial_bound c ?_).trans hc
  rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr ht.1) (sub_pos.mpr hab).le)]
  exact (div_le_one (sub_pos.mpr hab)).mpr (sub_le_sub_right ht.2 a)

end Mukanov

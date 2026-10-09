import Mathlib

/-! Finite rational polynomials with kernel-checkable coefficient arithmetic.
The external generator supplies candidates. These lemmas establish their
meaning on the entire normalized cell. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mukanov

/-- Coefficients in increasing degree, evaluated by Horner's rule. -/
def certificatePolynomial : List ℚ → ℝ → ℝ
  | [], _ => 0
  | a::c, x => (a:ℝ)+x*certificatePolynomial c x

def certificatePolyAdd : List ℚ → List ℚ → List ℚ
  | [],d => d
  | c,[] => c
  | a::c,b::d => (a+b)::certificatePolyAdd c d

def certificatePolyScale (a : ℚ) (c : List ℚ) : List ℚ := c.map (fun b => a*b)

def certificatePolyMul : List ℚ → List ℚ → List ℚ
  | [],_ => []
  | a::c,d => certificatePolyAdd (certificatePolyScale a d) (0::certificatePolyMul c d)

def certificatePolyDeriv : List ℚ → List ℚ
  | [] => []
  | _::c => certificatePolyAdd c (0::certificatePolyDeriv c)

def certificatePolyBound (c : List ℚ) : ℚ := (c.map abs).sum

theorem certificate_polynomial_add (c d : List ℚ) (x : ℝ) :
    certificatePolynomial (certificatePolyAdd c d) x=
      certificatePolynomial c x+certificatePolynomial d x := by
  induction c generalizing d with
  | nil => simp [certificatePolyAdd,certificatePolynomial]
  | cons a c ih =>
    cases d with
    | nil => simp [certificatePolyAdd,certificatePolynomial]
    | cons b d => simp [certificatePolyAdd,certificatePolynomial,ih]; ring

theorem certificate_polynomial_scale (a : ℚ) (c : List ℚ) (x : ℝ) :
    certificatePolynomial (certificatePolyScale a c) x=(a:ℝ)*certificatePolynomial c x := by
  induction c with
  | nil => simp [certificatePolyScale,certificatePolynomial]
  | cons b c ih =>
    simp only [certificatePolyScale,List.map_cons,certificatePolynomial,Rat.cast_mul]
    change _+(x*certificatePolynomial (certificatePolyScale a c) x)=_
    rw [ih]
    ring

theorem certificate_polynomial_mul (c d : List ℚ) (x : ℝ) :
    certificatePolynomial (certificatePolyMul c d) x=
      certificatePolynomial c x*certificatePolynomial d x := by
  induction c with
  | nil => simp [certificatePolyMul,certificatePolynomial]
  | cons a c ih =>
    simp only [certificatePolyMul,certificate_polynomial_add,certificate_polynomial_scale,
      certificatePolynomial,Rat.cast_zero,zero_add,ih]
    ring

theorem certificate_polynomial_derivative (c : List ℚ) (x : ℝ) :
    HasDerivAt (certificatePolynomial c) (certificatePolynomial (certificatePolyDeriv c) x) x := by
  induction c with
  | nil => simpa only [certificatePolynomial,certificatePolyDeriv] using hasDerivAt_const x (0:ℝ)
  | cons a c ih =>
    have h := ((hasDerivAt_id x).mul ih).const_add (a:ℝ)
    simpa only [certificatePolyDeriv,certificate_polynomial_add,certificatePolynomial,
      Rat.cast_zero,zero_add,one_mul,Pi.mul_apply,id_eq] using h

theorem certificate_poly_bound_nonnegative (c : List ℚ) : 0 ≤ certificatePolyBound c := by
  exact List.sum_nonneg (fun x hx => by obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx; exact abs_nonneg a)

theorem certificate_polynomial_bound (c : List ℚ) {x : ℝ} (hx : |x| ≤ 1) :
    |certificatePolynomial c x| ≤ (certificatePolyBound c:ℝ) := by
  induction c with
  | nil => simp [certificatePolynomial,certificatePolyBound]
  | cons a c ih =>
    have hn : (0:ℝ) ≤ (certificatePolyBound c:ℝ) := by exact_mod_cast certificate_poly_bound_nonnegative c
    calc
      _ ≤ |(a:ℝ)|+|x*certificatePolynomial c x| := abs_add_le _ _
      _ = |(a:ℝ)|+|x| * |certificatePolynomial c x| := by rw [abs_mul]
      _ ≤ |(a:ℝ)|+1*(certificatePolyBound c:ℝ) :=
        add_le_add le_rfl (mul_le_mul hx ih (abs_nonneg _) (by norm_num))
      _ = _ := by simp [certificatePolyBound]

theorem certificate_polynomial_cell_bound (c : List ℚ) {a b t bound : ℝ}
    (hab : a<b) (ht : t ∈ Set.Icc a b) (hc : (certificatePolyBound c:ℝ) ≤ bound) :
    |certificatePolynomial c ((t-a)/(b-a))| ≤ bound := by
  apply (certificate_polynomial_bound c ?_).trans hc
  rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr ht.1) (sub_pos.mpr hab).le)]
  exact (div_le_one (sub_pos.mpr hab)).mpr (sub_le_sub_right ht.2 a)

theorem bernstein_coefficient_enclosure {n : ℕ} (c : Fin (n+1) → ℝ)
    (lo hi : ℝ) (hc : ∀ i,lo ≤ c i ∧ c i ≤ hi) (x : unitInterval) :
    lo ≤ ∑ i : Fin (n+1),bernstein n i x*c i ∧ ∑ i : Fin (n+1),bernstein n i x*c i ≤ hi := by
  constructor
  · calc
      lo = (∑ i : Fin (n+1),bernstein n i x)*lo := by rw [bernstein.probability,one_mul]
      _ = ∑ i : Fin (n+1),bernstein n i x*lo := Finset.sum_mul _ _ _
      _ ≤ _ := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hc i).1 (bernstein_nonneg))
  · calc
      _ ≤ ∑ i : Fin (n+1),bernstein n i x*hi :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hc i).2 bernstein_nonneg)
      _ = (∑ i : Fin (n+1),bernstein n i x)*hi := (Finset.sum_mul _ _ _).symm
      _ = hi := by rw [bernstein.probability,one_mul]

end Mukanov

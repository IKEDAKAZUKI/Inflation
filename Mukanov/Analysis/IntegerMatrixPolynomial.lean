import Mukanov.Analysis.IntegerPolynomial
import Mukanov.Analysis.MatrixCertificateNorm

/-! Finite integer convolution arithmetic for dyadic matrix-polynomial data. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mukanov
open Set
open scoped Matrix.Norms.L2Operator

abbrev IntegerMatrixPolynomial := Phase → Phase → List ℤ

def integerMatrixEval (P : IntegerMatrixPolynomial) (x : ℝ) : Mat4 :=
  fun i j => integerPolynomial (P i j) x

def integerMatrixBound (P : IntegerMatrixPolynomial) : ℤ :=
  ∑ i,∑ j,integerPolyBound (P i j)

def integerMatrixAdd (P Q : IntegerMatrixPolynomial) : IntegerMatrixPolynomial :=
  fun i j => integerPolyAdd (P i j) (Q i j)

def integerMatrixScale (a : ℤ) (P : IntegerMatrixPolynomial) : IntegerMatrixPolynomial :=
  fun i j => integerPolyScale a (P i j)

def integerMatrixSub (P Q : IntegerMatrixPolynomial) : IntegerMatrixPolynomial :=
  integerMatrixAdd P (integerMatrixScale (-1) Q)

def integerMatrixOne (a : ℤ) : IntegerMatrixPolynomial :=
  fun i j => if i=j then [a] else []

def integerMatrixMul (P Q : IntegerMatrixPolynomial) : IntegerMatrixPolynomial :=
  fun i j => integerPolyAdd
    (integerPolyAdd (integerPolyMul (P i (0,0)) (Q (0,0) j))
      (integerPolyMul (P i (0,1)) (Q (0,1) j)))
    (integerPolyAdd (integerPolyMul (P i (1,0)) (Q (1,0) j))
      (integerPolyMul (P i (1,1)) (Q (1,1) j)))

def integerMatrixDeriv (P : IntegerMatrixPolynomial) : IntegerMatrixPolynomial :=
  fun i j => integerPolyDeriv (P i j)

theorem integer_matrix_add_eval (P Q : IntegerMatrixPolynomial) (x : ℝ) :
    integerMatrixEval (integerMatrixAdd P Q) x=integerMatrixEval P x+integerMatrixEval Q x := by
  ext i j
  exact integer_polynomial_add _ _ x

theorem integer_matrix_scale_eval (a : ℤ) (P : IntegerMatrixPolynomial) (x : ℝ) :
    integerMatrixEval (integerMatrixScale a P) x=(a:ℝ) • integerMatrixEval P x := by
  ext i j
  exact integer_polynomial_scale a _ x

theorem integer_matrix_sub_eval (P Q : IntegerMatrixPolynomial) (x : ℝ) :
    integerMatrixEval (integerMatrixSub P Q) x=integerMatrixEval P x-integerMatrixEval Q x := by
  rw [integerMatrixSub,integer_matrix_add_eval,integer_matrix_scale_eval]
  simp [sub_eq_add_neg]

theorem integer_matrix_one_eval (a : ℤ) (x : ℝ) :
    integerMatrixEval (integerMatrixOne a) x=(a:ℝ) • (1:Mat4) := by
  ext i j
  by_cases h : i=j <;> simp [integerMatrixEval,integerMatrixOne,integerPolynomial,Matrix.one_apply,h]

theorem integer_matrix_mul_eval (P Q : IntegerMatrixPolynomial) (x : ℝ) :
    integerMatrixEval (integerMatrixMul P Q) x=integerMatrixEval P x*integerMatrixEval Q x := by
  ext i j
  simp [integerMatrixEval,integerMatrixMul,integer_polynomial_add,integer_polynomial_mul,
    Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two]

theorem integer_matrix_bound_nonnegative (P : IntegerMatrixPolynomial) :
    0 ≤ integerMatrixBound P := by
  exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => integer_poly_bound_nonnegative _))

theorem integer_matrix_spectral_bound (P : IntegerMatrixPolynomial) {x : ℝ}
    (hx : |x| ≤ 1) : ‖integerMatrixEval P x‖ ≤ (integerMatrixBound P:ℝ) := by
  apply (matrix_spectral_le_entry_sum _).trans
  calc
    _ ≤ ∑ i,∑ j,(integerPolyBound (P i j):ℝ) :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => integer_polynomial_bound _ hx))
    _ = _ := by simp [integerMatrixBound]

def matrix4Basis (i j : Phase) : Mat4 := fun k l => if k=i ∧ l=j then 1 else 0

theorem matrix4_basis_sum (M : Mat4) :
    (∑ i,∑ j,M i j • matrix4Basis i j)=M := by
  ext i j
  change (∑ k : Phase,∑ l : Phase,M k l*(if i=k ∧ j=l then (1:ℝ) else 0))=M i j
  simp [ite_and,eq_comm]

theorem matrix_derivative_of_entries (F : ℝ → Mat4) (V : Mat4) (x : ℝ)
    (h : ∀ i j,HasDerivAt (fun t => F t i j) (V i j) x) :
    HasDerivAt F V x := by
  have hs := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => (h i j).smul_const (matrix4Basis i j)))
  simpa only [matrix4_basis_sum] using hs

theorem integer_matrix_derivative (P : IntegerMatrixPolynomial) (x : ℝ) :
    HasDerivAt (integerMatrixEval P) (integerMatrixEval (integerMatrixDeriv P) x) x :=
  matrix_derivative_of_entries _ _ _ (fun i j => integer_polynomial_derivative _ x)

/-- Dyadic denominator is explicit and positive. -/
def dyadicMatrixValue (bits : ℕ) (P : IntegerMatrixPolynomial) (x : ℝ) : Mat4 :=
  (1/(2:ℝ)^bits) • integerMatrixEval P x

theorem dyadic_matrix_bound (bits : ℕ) (P : IntegerMatrixPolynomial) {x : ℝ}
    (hx : |x| ≤ 1) : ‖dyadicMatrixValue bits P x‖ ≤ (integerMatrixBound P:ℝ)/(2:ℝ)^bits := by
  unfold dyadicMatrixValue
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0<1/(2:ℝ)^bits)]
  calc
    _ ≤ (1/(2:ℝ)^bits)*(integerMatrixBound P:ℝ) :=
      mul_le_mul_of_nonneg_left (integer_matrix_spectral_bound P hx) (by positivity)
    _ = _ := by ring

def dyadicMatrixCell (bits : ℕ) (P : IntegerMatrixPolynomial) (mid radius : ℝ) (t : ℝ) : Mat4 :=
  dyadicMatrixValue bits P ((t-mid)/radius)

theorem dyadic_matrix_cell_derivative (bits : ℕ) (P : IntegerMatrixPolynomial) (mid radius t : ℝ) :
    HasDerivAt (dyadicMatrixCell bits P mid radius)
      ((1/radius:ℝ) • dyadicMatrixValue bits (integerMatrixDeriv P) ((t-mid)/radius)) t := by
  have hc := ((hasDerivAt_id t).sub_const mid).div_const radius
  have h := ((integer_matrix_derivative P ((t-mid)/radius)).scomp t hc).const_smul (1/(2:ℝ)^bits)
  convert! h using 1 <;> simp [dyadicMatrixCell,dyadicMatrixValue,smul_smul,one_div,mul_comm,Function.comp_def]

theorem centered_cell_coordinate_bound {a radius t : ℝ} (hr : 0<radius)
    (ht : t ∈ Icc (a-radius) (a+radius)) : |(t-a)/radius| ≤ 1 := by
  apply abs_le.mpr
  constructor
  · apply (le_div_iff₀ hr).mpr
    linarith [ht.1]
  · apply (div_le_iff₀ hr).mpr
    linarith [ht.2]

end Mukanov

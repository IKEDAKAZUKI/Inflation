import Inflation.Symplectic.FiniteFactorization

/-! Signed real GL(2) elimination with a proved finite pivot alternative.
Negative determinants and a vanishing initial pivot are retained. -/
noncomputable section
set_option autoImplicit false
namespace Inflation.Sp4

def e12 (t : ℝ) : Block := !![1,t;0,1]
def e21 (t : ℝ) : Block := !![1,0;t,1]
def diag2 (a d : ℝ) : Block := !![a,0;0,d]
def rowSwap : Block := !![0,1;-1,0]

@[simp] theorem e12_det (t : ℝ) : Matrix.det (e12 t)=1 := by simp [e12,Matrix.det_fin_two]
@[simp] theorem e21_det (t : ℝ) : Matrix.det (e21 t)=1 := by simp [e21,Matrix.det_fin_two]
@[simp] theorem row_swap_det : Matrix.det rowSwap=1 := by norm_num [rowSwap,Matrix.det_fin_two]

 theorem e12_inv (t : ℝ) : (e12 t)⁻¹=e12 (-t) := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;> simp [e12,Matrix.mul_apply,Fin.sum_univ_two]

 theorem e21_inv (t : ℝ) : (e21 t)⁻¹=e21 (-t) := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;> simp [e21,Matrix.mul_apply,Fin.sum_univ_two]

 theorem diag2_inv (a d : ℝ) (ha : a ≠ 0) (hd : d ≠ 0) :
    (diag2 a d)⁻¹=diag2 a⁻¹ d⁻¹ := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag2,Matrix.mul_apply,Fin.sum_univ_two,ha,hd]

 theorem row_swap_inverse : (-rowSwap)*rowSwap=1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [rowSwap,Matrix.mul_apply,Fin.sum_univ_two]

 theorem row_swap_inv : rowSwap⁻¹ = -rowSwap := Matrix.inv_eq_left_inv row_swap_inverse

 theorem row_swap_neg_inv : (-rowSwap)⁻¹ = rowSwap :=
  Matrix.inv_eq_right_inv row_swap_inverse

 theorem pivot_factorization (A : Block) (ha : A 0 0 ≠ 0) :
    A=e21 (A 1 0/A 0 0)*diag2 (A 0 0) (Matrix.det A/A 0 0)*e12 (A 0 1/A 0 0) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [e12,e21,diag2,Matrix.mul_apply,Fin.sum_univ_two,Matrix.det_fin_two]
  all_goals field_simp
  all_goals ring

 theorem row_swap_pivot (A : Block) : (rowSwap*A) 0 0=A 1 0 := by
  simp [rowSwap,Matrix.mul_apply,Fin.sum_univ_two]

 theorem swapped_pivot_nonzero (A : Block) (hd : Matrix.det A ≠ 0) (ha : A 0 0=0) :
    (rowSwap*A) 0 0 ≠ 0 := by
  rw [row_swap_pivot]
  intro hc
  apply hd
  simp [Matrix.det_fin_two,ha,hc]

 theorem swapped_det_nonzero (A : Block) (hd : Matrix.det A ≠ 0) :
    Matrix.det (rowSwap*A) ≠ 0 := by simpa [Matrix.det_mul] using hd

 theorem swap_restore (A : Block) : (-rowSwap)*(rowSwap*A)=A := by
  rw [← mul_assoc,row_swap_inverse,one_mul]

end Inflation.Sp4

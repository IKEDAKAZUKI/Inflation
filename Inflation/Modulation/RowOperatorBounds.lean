import Inflation.Modulation.PhysicalPairing

/-! Norm-controlled row and matrix operations in the fixed physical coordinates. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Modulation
open Features
open scoped Matrix.Norms.L2Operator

def rowEmbeddingLinear : Row4 →ₗ[ℝ] Mat4 where
  toFun := matrixFromRow
  map_add' u v := by ext i j;by_cases hi : i=q <;> simp [matrixFromRow,hi]
  map_smul' c v := by ext i j;by_cases hi : i=q <;> simp [matrixFromRow,hi]

def rowObservationLinear : Mat4 →ₗ[ℝ] Row4 where
  toFun := observeRow
  map_add' _u _v := rfl
  map_smul' _c _v := rfl

def rowProductConstant : ℝ :=
  ‖rowObservationLinear.toContinuousLinearMap‖*‖rowEmbeddingLinear.toContinuousLinearMap‖+1

theorem rowProductConstant_pos : 0<rowProductConstant := by unfold rowProductConstant;positivity

theorem row_product_norm (w : Row4) (A : Mat4) :
    ‖Matrix.vecMul w A‖≤rowProductConstant*‖w‖*‖A‖ := by
  let O := rowObservationLinear.toContinuousLinearMap
  let E := rowEmbeddingLinear.toContinuousLinearMap
  have hid : Matrix.vecMul w A=observeRow (matrixFromRow w*A) := by
    funext j
    simp [observeRow,matrixFromRow,Matrix.mul_apply,Matrix.vecMul,dotProduct]
  rw [hid]
  change ‖O (E w*A)‖≤_
  calc
    _ ≤ ‖O‖*‖E w*A‖ := O.le_opNorm _
    _ ≤ ‖O‖*(‖E w‖*‖A‖) := mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg O)
    _ ≤ ‖O‖*((‖E‖*‖w‖)*‖A‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (E.le_opNorm w) (norm_nonneg A)) (norm_nonneg O)
    _ ≤ _ := by
      dsimp [O,E,rowProductConstant]
      nlinarith [norm_nonneg w,norm_nonneg A]

theorem row_product_difference (v L : Row4) (A : Mat4) :
    ‖Matrix.vecMul v A-L‖≤rowProductConstant*‖v-L‖*‖A‖+
      rowProductConstant*‖L‖*‖A-1‖ := by
  have he : Matrix.vecMul v A-L=Matrix.vecMul (v-L) A+Matrix.vecMul L (A-1) := by
    simp [Matrix.sub_vecMul,Matrix.vecMul_sub]
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add (row_product_norm _ _) (row_product_norm _ _))

def matrixEntryLinear (i j : Phase) : Mat4 →ₗ[ℝ] ℝ where
  toFun A := A i j
  map_add' _A _B := rfl
  map_smul' _c _A := rfl

def matrixEntryConstant : ℝ := (∑ i : Phase,∑ j : Phase,‖(matrixEntryLinear i j).toContinuousLinearMap‖)+1

theorem matrixEntryConstant_pos : 0< matrixEntryConstant := by unfold matrixEntryConstant;positivity

theorem matrix_entry_bound (A : Mat4) (i j : Phase) : |A i j|≤ matrixEntryConstant*‖A‖ := by
  have he := (matrixEntryLinear i j).toContinuousLinearMap.le_opNorm A
  have h1 := Finset.single_le_sum (fun k _ => norm_nonneg ((matrixEntryLinear i k).toContinuousLinearMap)) (Finset.mem_univ j)
  have h2 : (∑ l : Phase,‖(matrixEntryLinear i l).toContinuousLinearMap‖)≤
      ∑ k : Phase,∑ l : Phase,‖(matrixEntryLinear k l).toContinuousLinearMap‖ := Finset.single_le_sum (fun k _ =>
    Finset.sum_nonneg (fun l _ => norm_nonneg ((matrixEntryLinear k l).toContinuousLinearMap))) (Finset.mem_univ i)
  have hconst : ‖(matrixEntryLinear i j).toContinuousLinearMap‖≤ matrixEntryConstant := by
    dsimp [matrixEntryConstant]
    linarith [h1,h2]
  exact he.trans (mul_le_mul_of_nonneg_right hconst (norm_nonneg _))

end Inflation.Modulation

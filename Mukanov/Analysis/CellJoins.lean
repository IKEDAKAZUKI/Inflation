import Mukanov.Analysis.ResidualBudget
import Mukanov.Analysis.PreconditionedResidual

/-! The actual change of approximation is included in every cell transition. -/
noncomputable section
set_option autoImplicit false
namespace Mukanov
open Set
open scoped Matrix.Norms.L2Operator

def joinedResidualBudget (delta : ℝ) (cell : ℝ × ℝ) : ℝ :=
  (1+cell.2)*(1+delta)*Real.exp cell.1-1

theorem relative_product_error (J E : Mat4) {chi delta : ℝ}
    (hJ : ‖J-1‖ ≤ chi) (hE : ‖E-1‖ ≤ delta) :
    ‖J*E-1‖ ≤ (1+chi)*(1+delta)-1 := by
  have hd : 0 ≤ delta := (norm_nonneg _).trans hE
  have hc : 0 ≤ chi := (norm_nonneg _).trans hJ
  have hn : ‖J‖ ≤ 1+chi := by
    calc
      _ = ‖(J-1)+1‖ := by rw [sub_add_cancel]
      _ ≤ ‖J-1‖+‖(1:Mat4)‖ := norm_add_le _ _
      _ ≤ _ := by rw [norm_one]; linarith
  have he : J*E-1=J*(E-1)+(J-1) := by noncomm_ring
  rw [he]
  calc
    _ ≤ ‖J*(E-1)‖+‖J-1‖ := norm_add_le _ _
    _ ≤ ‖J‖*‖E-1‖+‖J-1‖ := add_le_add (norm_mul_le J (E-1)) le_rfl
    _ ≤ (1+chi)*delta+chi :=
      add_le_add (mul_le_mul hn hE (norm_nonneg _) (by linarith)) hJ
    _ = _ := by ring

theorem actual_relative_cell_switch (F P Q : Mat4) (hp : Matrix.det P ≠ 0) :
    Q⁻¹*F=(Q⁻¹*P)*(P⁻¹*F) := by
  rw [mul_assoc,← mul_assoc P,Matrix.mul_nonsing_inv P (isUnit_iff_ne_zero.mpr hp)]
  simp

theorem actual_relative_cell_switch_bound (F P Q : Mat4) {chi delta : ℝ}
    (hp : Matrix.det P ≠ 0)
    (hjoin : ‖Q⁻¹*P-1‖ ≤ chi) (herror : ‖P⁻¹*F-1‖ ≤ delta) :
    ‖Q⁻¹*F-1‖ ≤ (1+chi)*(1+delta)-1 := by
  rw [actual_relative_cell_switch F P Q hp]
  exact relative_product_error _ _ hjoin herror

theorem exact_relative_cell_join (P Q : Mat4) (hq : Matrix.det Q ≠ 0) (heq : P=Q) :
    ‖Q⁻¹*P-1‖=0 := by
  rw [heq,Matrix.nonsing_inv_mul Q (isUnit_iff_ne_zero.mpr hq)]
  simp

theorem preconditioned_cell_join_bound (P Q B : Mat4) {rho eta : ℝ}
    (hdef : ‖1-B*Q‖ ≤ rho) (hrho : rho<1)
    (hjoin : ‖B*(P-Q)‖ ≤ eta) :
    ‖Q⁻¹*P-1‖ ≤ eta/(1-rho) := by
  have hq := preconditioner_determinant_ne_zero Q B hdef hrho
  have he : Q⁻¹*P-1=Q⁻¹*(P-Q) := by
    rw [mul_sub,Matrix.nonsing_inv_mul Q (isUnit_iff_ne_zero.mpr hq)]
  rw [he]
  exact (preconditioned_residual_norm Q B (P-Q) hdef hrho).trans
    (div_le_div_of_nonneg_right hjoin (sub_pos.mpr hrho).le)

/-- One proved cell evolution followed by a proved approximation switch. -/
theorem original_residual_cell_step (F P Q K R : ℝ → Mat4)
    (a b q delta chi : ℝ) (hab : a ≤ b)
    (hF : ∀ t ∈ Icc a b,HasDerivAt F (K t*F t) t)
    (hP : ∀ t ∈ Icc a b,HasDerivAt P (K t*P t+R t) t)
    (hinv : ∀ t ∈ Icc a b,Matrix.det (P t) ≠ 0)
    (hres : ∀ t ∈ Icc a b,‖(P t)⁻¹*R t‖ ≤ q)
    (hinit : ‖(P a)⁻¹*F a-1‖ ≤ delta)
    (hjoin : ‖(Q b)⁻¹*P b-1‖ ≤ chi) :
    ‖(Q b)⁻¹*F b-1‖ ≤ joinedResidualBudget delta (q*(b-a),chi) := by
  have hb : b ∈ Icc a b := ⟨hab,le_rfl⟩
  have h := (original_relative_residual_bound F P K R a b q delta hF hP hinv hres hinit b hb).1
  exact (actual_relative_cell_switch_bound (F b) (P b) (Q b) (hinv b hb) hjoin h).trans
    (le_of_eq (by simp [joinedResidualBudget]; ring))

theorem joined_budget_exact_join (delta theta : ℝ) :
    joinedResidualBudget delta (theta,0)=residualBudget delta theta := by
  simp [joinedResidualBudget,residualBudget]

theorem joined_budget_list_formula (delta : ℝ) (cells : List (ℝ × ℝ)) :
    1+cells.foldl joinedResidualBudget delta=
      (1+delta)*Real.exp ((cells.map Prod.fst).sum)*
        (cells.map (fun c => 1+c.2)).prod := by
  induction cells generalizing delta with
  | nil => simp
  | cons c cells ih =>
    rw [List.foldl_cons,ih]
    simp only [List.map_cons,List.sum_cons,List.prod_cons,Real.exp_add,joinedResidualBudget]
    ring

theorem joined_budget_zero_joins (delta : ℝ) (cells : List ℝ) :
    (cells.map (fun theta => (theta,0))).foldl joinedResidualBudget delta=
      residualBudget delta cells.sum := by
  induction cells generalizing delta with
  | nil => simp [residualBudget]
  | cons theta cells ih =>
    simp only [List.map_cons,List.foldl_cons,joined_budget_exact_join,ih,List.sum_cons,
      residual_budget_compose]

end Mukanov

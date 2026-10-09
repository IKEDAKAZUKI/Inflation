import Inflation.Bosonic.InvertibleGaussianEB

/-! Constructive real rank-one response factors and the exact input quadrature.
All factors are derived from the original singular matrix. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic

theorem nonzero_matrix_entry (X : Mat2) (hX : X ≠ 0) :
    ∃ r c : Fin 2, X r c ≠ 0 := by
  by_contra h
  push Not at h
  apply hX
  ext r c
  exact h r c

lemma singular_pivot_factorization (X : Mat2) (hd : Matrix.det X=0)
    (r c : Fin 2) (hp : X r c ≠ 0) (i j : Fin 2) :
    X i j=(X i c / X r c)*X r j := by
  rw [Matrix.det_fin_two] at hd
  fin_cases r <;> fin_cases c <;> fin_cases i <;> fin_cases j <;>
    norm_num at hp ⊢ <;> field_simp <;> nlinarith [hd]

/-- Every nonzero singular response is an actual nontrivial outer product. -/
theorem rank_one_response_factors (X : Mat2) (hd : Matrix.det X=0) (hX : X ≠ 0) :
    ∃ u v : Fin 2 → ℝ, u ≠ 0 ∧ v ≠ 0 ∧ ∀ i j, X i j=v i*u j := by
  obtain ⟨r,c,hp⟩ := nonzero_matrix_entry X hX
  refine ⟨X r,fun i => X i c / X r c,?_,?_,?_⟩
  · intro h
    exact hp (congrFun h c)
  · intro h
    have hzero := congrFun h r
    simp only [Pi.zero_apply,div_self hp] at hzero
    exact one_ne_zero hzero
  · exact singular_pivot_factorization X hd r c hp

def quadratureSquare (u : Fin 2 → ℝ) : ℝ := u 0^2+u 1^2

lemma quadrature_square_positive (u : Fin 2 → ℝ) (hu : u ≠ 0) :
    0 < quadratureSquare u := by
  have h0 := sq_nonneg (u 0)
  have h1 := sq_nonneg (u 1)
  by_contra h
  have hz : quadratureSquare u=0 := le_antisymm (not_lt.mp h) (add_nonneg h0 h1)
  apply hu
  ext i
  fin_cases i
  · change u 0=0
    dsimp [quadratureSquare] at hz
    nlinarith
  · change u 1=0
    dsimp [quadratureSquare] at hz
    nlinarith

def quadratureInputMatrix (u : Fin 2 → ℝ) : Mat2 :=
  !![u 0,u 1; -u 1 / quadratureSquare u,u 0 / quadratureSquare u]

/-- The first output quadrature is u^T R, in the unchanged Weyl convention. -/
theorem quadrature_input_det (u : Fin 2 → ℝ) (hu : u ≠ 0) :
    Matrix.det (quadratureInputMatrix u)=1 := by
  have hp := (quadrature_square_positive u hu).ne'
  simp only [quadratureInputMatrix,Matrix.det_fin_two,Matrix.of_apply,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_fin_one]
  field_simp
  simp only [quadratureSquare]
  ring

theorem quadrature_input_first_row (u : Fin 2 → ℝ) (j : Fin 2) :
    quadratureInputMatrix u 0 j=u j := by
  fin_cases j <;> rfl

end Inflation.Bosonic

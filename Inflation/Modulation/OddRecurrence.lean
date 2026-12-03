import Inflation.Modulation.AdjointReduction

/-! Coefficient uniqueness for the odd analytic adjoint solution.
The recurrence follows from the fourth-order curvature equation. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Modulation

def OddAdjointRecurrence (r m : ℝ) (a : ℕ → ℝ) : Prop :=
  ∀ k : ℕ,indicial r m (2*(k : ℝ)+3)*a (k+1)+
    (2*(2*(k : ℝ)+1)^2+m^2-2)*a k+(if k=0 then 0 else a (k-1))=0

theorem odd_indicial_nonzero (r m : ℝ) (hr : r ≠ 0) (k : ℕ) :
    indicial r m (2*(k : ℝ)+3) ≠ 0 :=
  (indicial_positive r m hr (by have hk : (0 : ℝ)≤k := Nat.cast_nonneg k; linarith)).ne'

/-- The coefficient recurrence has a unique odd sequence for a specified
linear coefficient. Analytic convergence is an additional source construction. -/
theorem odd_coefficients_unique (r m : ℝ) (hr : r ≠ 0)
    (a b : ℕ → ℝ) (ha : OddAdjointRecurrence r m a) (hb : OddAdjointRecurrence r m b)
    (h0 : a 0=b 0) : a=b := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact h0
    | succ k =>
      have hk := ih k (Nat.lt_succ_self k)
      have hk1 := ih (k-1) (Nat.lt_succ_of_le (Nat.sub_le k 1))
      have h1 := ha k
      have h2 := hb k
      rw [hk,hk1] at h1
      have hp : indicial r m (2*(k : ℝ)+3)*(a (k+1)-b (k+1))=0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left (odd_indicial_nonzero r m hr k))

theorem zero_odd_coefficients (r m : ℝ) : OddAdjointRecurrence r m (fun _ => 0) := by
  intro k
  simp

/-- The nonzero odd analytic branch has a nonzero linear coefficient once
its Taylor recurrence and a nonzero coefficient have been established. -/
theorem odd_linear_coefficient_nonzero (r m : ℝ) (hr : r ≠ 0) (a : ℕ → ℝ)
    (ha : OddAdjointRecurrence r m a) (ha0 : ∃ k,a k ≠ 0) : a 0 ≠ 0 := by
  intro h0
  have he := odd_coefficients_unique r m hr a (fun _ => 0) ha (zero_odd_coefficients r m) h0
  obtain ⟨k,hk⟩ := ha0
  exact hk (congrFun he k)

/-- The coefficient of x^(n-2) from the lower-order terms in the curvature equation. -/
theorem fourth_lower_coefficient (n m : ℝ) :
    2*(n-2)*(n-3)+2*(n-2)+(m^2-2)=2*(n-2)^2+m^2-2 := by ring

/-- The first recurrence entry yields the cubic coefficient of the regular solution. -/
theorem odd_normalized_cubic (r m : ℝ) (hr : r ≠ 0) (a : ℕ → ℝ)
    (ha : OddAdjointRecurrence r m a) (h0 : a 0=1) :
    a 1= -m^2/(6*physicalMassSq r m) := by
  apply normalized_cubic_coefficient r m (a 1) hr
  have h := ha 0
  norm_num [indicial,h0] at h
  nlinarith

end Inflation.Modulation

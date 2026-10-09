import Mukanov.QSI.RegularizedBessel

namespace Mukanov

noncomputable def real0F1Term (a x : ℝ) (n : ℕ) : ℝ :=
  (n.factorial : ℝ)⁻¹*(Real.Gamma (a+n))⁻¹*x^n

lemma real0F1Term_hasSum (a x : ℝ) : HasSum (real0F1Term a x) (real0F1 a x) :=
  real0F1_hasSum a x

@[simp] lemma real0F1Term_zero (a x : ℝ) : real0F1Term a x 0=(Real.Gamma a)⁻¹ := by
  simp [real0F1Term]

/-- The original Gamma recurrence preserves the negative first factor. -/
lemma real0F1Term_succ (a x : ℝ) (n : ℕ) (ha : a+n ≠ 0) :
    real0F1Term a x (n+1)=real0F1Term a x n*x/((n+1)*(a+n)) := by
  have hg := Real.Gamma_add_one ha
  have he : a+(n+1 : ℕ)=(a+n)+1 := by push_cast; ring
  unfold real0F1Term
  rw [he,hg,Nat.factorial_succ,pow_succ]
  push_cast
  simp only [mul_inv,div_eq_mul_inv]
  ring

/-- For the benchmark order range the tail ratio is uniformly at most 1/2,
after the potentially negative initial factor has been evaluated explicitly. -/
lemma real0F1Term_tail_ratio {a x : ℝ} (ha : -1/2 ≤ a) (hx : |x| ≤ 1/2)
    {n : ℕ} (hn : 1 ≤ n) :
    |real0F1Term a x (n+1)| ≤ (1/2)*|real0F1Term a x n| := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have han : 0 < a+n := by linarith
  have hd : 1 ≤ (n+1 : ℝ)*(a+n) := by nlinarith only [ha,hn']
  rw [real0F1Term_succ a x n han.ne',abs_div,abs_mul,
    abs_of_pos (mul_pos (by positivity : (0:ℝ) < n+1) han)]
  apply (div_le_iff₀ (mul_pos (by positivity : (0:ℝ) < n+1) han)).mpr
  have h1 := mul_le_mul_of_nonneg_left hx (abs_nonneg (real0F1Term a x n))
  have h2 := mul_le_mul_of_nonneg_left hd (mul_nonneg (by norm_num : (0:ℝ) ≤ 1/2)
    (abs_nonneg (real0F1Term a x n)))
  nlinarith only [h1,h2]

/-- Certified truncation of the actual canonical 0F1, using its first unused
term and a proved uniform tail ratio. -/
theorem real0F1_truncation {a x : ℝ} (ha : -1/2 ≤ a) (hx : |x| ≤ 1/2)
    {N : ℕ} (hN : 1 ≤ N) :
    |real0F1 a x-∑ k ∈ Finset.range N, real0F1Term a x k| ≤ 2*|real0F1Term a x N| := by
  have hs := (hasSum_nat_add_iff' N).mpr (real0F1Term_hasSum a x)
  have hb (k : ℕ) : ‖real0F1Term a x (k+N)‖ ≤ |real0F1Term a x N| * (1/2 : ℝ)^k := by
    induction k with
    | zero => simp [Real.norm_eq_abs]
    | succ k ih =>
      rw [Real.norm_eq_abs]
      have hr := real0F1Term_tail_ratio ha hx (n := k+N) (by omega)
      rw [show k+1+N=(k+N)+1 by omega,pow_succ]
      have h := mul_le_mul_of_nonneg_left ih (by norm_num : (0:ℝ) ≤ 1/2)
      rw [Real.norm_eq_abs] at h
      nlinarith only [hr,h]
  have h := norm_sub_le_of_geometric_bound_of_hasSum
    (by norm_num : (1/2 : ℝ) < 1) hb hs 0
  norm_num [Real.norm_eq_abs,abs_sub_comm] at h ⊢
  nlinarith only [h]

end Mukanov

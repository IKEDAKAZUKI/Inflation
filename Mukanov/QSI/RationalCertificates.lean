import Mukanov.QSI.BoundaryDiffusion
import Mukanov.QSI.SlowNoise
import Mukanov.Paper.ConcreteCompletion

namespace Mukanov
open scoped Matrix.Norms.L2Operator

/-- Closed rational enclosures. Every operation below is checked in Lean. -/
def RationalBound (l u x : ℝ) : Prop := l ≤ x ∧ x ≤ u

lemma rationalBound_add {a b c d l u x y : ℝ}
    (hx : RationalBound a b x) (hy : RationalBound c d y)
    (hl : l ≤ a+c) (hu : b+d ≤ u) : RationalBound l u (x+y) := by
  constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]

lemma rationalBound_neg {a b l u x : ℝ} (hx : RationalBound a b x)
    (hl : l ≤ -b) (hu : -a ≤ u) : RationalBound l u (-x) := by
  constructor <;> linarith [hx.1,hx.2]

lemma rationalBound_mul {a b c d l u x y : ℝ}
    (hx : RationalBound a b x) (hy : RationalBound c d y)
    (hlac : l ≤ a*c) (hlad : l ≤ a*d) (hlbc : l ≤ b*c) (hlbd : l ≤ b*d)
    (huac : a*c ≤ u) (huad : a*d ≤ u) (hubc : b*c ≤ u) (hubd : b*d ≤ u) :
    RationalBound l u (x*y) := by
  have ha : RationalBound l u (a*y) := by
    rcases le_total 0 a with h | h
    · exact ⟨hlac.trans (mul_le_mul_of_nonneg_left hy.1 h),
        (mul_le_mul_of_nonneg_left hy.2 h).trans huad⟩
    · exact ⟨hlad.trans (mul_le_mul_of_nonpos_left hy.2 h),
        (mul_le_mul_of_nonpos_left hy.1 h).trans huac⟩
  have hb : RationalBound l u (b*y) := by
    rcases le_total 0 b with h | h
    · exact ⟨hlbc.trans (mul_le_mul_of_nonneg_left hy.1 h),
        (mul_le_mul_of_nonneg_left hy.2 h).trans hubd⟩
    · exact ⟨hlbd.trans (mul_le_mul_of_nonpos_left hy.2 h),
        (mul_le_mul_of_nonpos_left hy.1 h).trans hubc⟩
  rcases le_total 0 y with h | h
  · exact ⟨ha.1.trans (mul_le_mul_of_nonneg_right hx.1 h),
      (mul_le_mul_of_nonneg_right hx.2 h).trans hb.2⟩
  · exact ⟨hb.1.trans (mul_le_mul_of_nonpos_right hx.2 h),
      (mul_le_mul_of_nonpos_right hx.1 h).trans ha.2⟩

lemma rationalBound_inv_pos {a b l u x : ℝ}
    (hx : RationalBound a b x) (ha : 0 < a)
    (hl : l ≤ 1/b) (hu : 1/a ≤ u) : RationalBound l u (1/x) := by
  exact ⟨hl.trans (one_div_le_one_div_of_le (ha.trans_le hx.1) hx.2),
    (one_div_le_one_div_of_le ha hx.1).trans hu⟩

noncomputable def expTaylor18 (x : ℝ) : ℝ := ∑ k ∈ Finset.range 18, x^k/k.factorial
noncomputable def expRemainder18 (x : ℝ) : ℝ := |x|^18*(19/((Nat.factorial 18 : ℝ)*18))

/-- Finite Taylor certificates retain an analytic remainder, not agreement
between two floating-point computations. -/
lemma rationalBound_exp {a b l u x : ℝ} (hx : RationalBound a b x)
    (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hl : l ≤ expTaylor18 a-expRemainder18 a)
    (hu : expTaylor18 b+expRemainder18 b ≤ u) : RationalBound l u (Real.exp x) := by
  have hea := Real.exp_bound ha (by norm_num : 0 < (18:ℕ))
  have heb := Real.exp_bound hb (by norm_num : 0 < (18:ℕ))
  change |Real.exp a-expTaylor18 a| ≤ expRemainder18 a at hea
  change |Real.exp b-expTaylor18 b| ≤ expRemainder18 b at heb
  constructor
  · apply le_trans _ (Real.exp_le_exp.mpr hx.1)
    linarith [(abs_le.mp hea).1]
  · apply le_trans (Real.exp_le_exp.mpr hx.2)
    linarith [(abs_le.mp heb).2]

lemma exp_eq_half_square (x : ℝ) : Real.exp x = Real.exp (x/2)*Real.exp (x/2) := by
  rw [← Real.exp_add]
  congr 1
  ring

lemma qsiFastVector_norm_sq_rational (mu : ℝ) :
    ‖qsiFastVector mu‖^2 = (qsiLambdaSlow mu^2+mu^2)/qsiGap mu^2 := by
  simp [qsiFastVector,qsiFastRow,PiLp.norm_sq_eq_of_L2,Real.norm_eq_abs,sq_abs,
    Fin.sum_univ_two,div_pow]
  ring

lemma qsiEigenDiffusion_fast_entry (mu a b c : ℝ) :
    qsiEigenDiffusion mu a b c 1 1 =
      (qsiLambdaSlow mu^2*a-2*qsiLambdaSlow mu*b+c)/qsiGap mu^2 := by
  simp [qsiEigenDiffusion,qsiEigenPInv,qsiDiffusionMatrix,Mat2.ofEntries,
    Matrix.mul_apply,Matrix.transpose_apply,Mat2.transpose,Fin.sum_univ_two,div_pow]
  ring

lemma qsiH_neg_form (alpha t : ℝ) :
    qsiH alpha t = (1-Real.exp (alpha*t))/(-alpha) := by
  unfold qsiH
  ring

end Mukanov

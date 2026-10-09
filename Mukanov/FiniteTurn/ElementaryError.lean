import Mukanov.FiniteTurn.ProfilePositive
import Mukanov.Analysis.IntegerPolynomial

/-! Real-function identities and error transport used by finite cell checks. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mukanov

theorem tanh_exponential_positive_form (x : ℝ) :
    Real.tanh x=(1-Real.exp (-2*x))/(1+Real.exp (-2*x)) := by
  have h : Real.exp (-2*x)=Real.exp (-x)*Real.exp (-x) := by
    rw [show -2*x=-x+-x by ring,Real.exp_add]
  rw [Real.tanh_eq,h]
  apply (div_eq_div_iff (ne_of_gt (add_pos (Real.exp_pos x) (Real.exp_pos (-x))))
    (ne_of_gt (by positivity : 0<1+Real.exp (-x)*Real.exp (-x)))).mpr
  have he : Real.exp x*Real.exp (-x)=1 := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  linear_combination 2*Real.exp (-x)*he

theorem tanh_exponential_negative_form (x : ℝ) :
    Real.tanh x=-(1-Real.exp (2*x))/(1+Real.exp (2*x)) := by
  have h := tanh_exponential_positive_form (-x)
  rw [Real.tanh_neg,show -2*(-x)=2*x by ring] at h
  have hh := congrArg Neg.neg h
  simpa only [neg_neg,neg_div] using hh

theorem quotient_tanh_error (s E e T epsilon rho : ℝ)
    (hs : |s|=1) (hE : 0 ≤ E) (he : |E-e| ≤ epsilon)
    (hr : |(1+e)*T-s*(1-e)| ≤ rho) :
    |s*(1-E)/(1+E)-T| ≤ rho+epsilon*(1+|T|) := by
  have hp : 0<1+E := by linarith
  have hid : s*(1-E)/(1+E)-T=
      (-((1+e)*T-s*(1-e))+(e-E)*(s+T))/(1+E) := by
    field_simp
    ring
  rw [hid,abs_div,abs_of_pos hp]
  have he' : |e-E| ≤ epsilon := by simpa only [abs_sub_comm] using he
  calc
    _ ≤ |-((1+e)*T-s*(1-e))+(e-E)*(s+T)| := div_le_self (abs_nonneg _) (by linarith)
    _ ≤ |(1+e)*T-s*(1-e)|+|e-E| * |s+T|  := by
      simpa only [abs_neg,abs_mul] using abs_add_le (-((1+e)*T-s*(1-e))) ((e-E)*(s+T))
    _ ≤ rho+epsilon*(1+|T|) := by
      apply add_le_add hr
      apply mul_le_mul he' _ (abs_nonneg _) ((abs_nonneg _).trans he')
      simpa only [hs] using abs_add_le s T

theorem scalar_product_error (a b A B : ℝ) :
    |a*b-A*B| ≤ |a-A| * |b|+|A| * |b-B| := by
  have h : a*b-A*B=(a-A)*b+A*(b-B) := by ring
  rw [h]
  simpa only [abs_mul] using abs_add_le ((a-A)*b) (A*(b-B))

theorem scalar_square_error (a A : ℝ) :
    |a^2-A^2| ≤ |a-A| * (|a|+|A|) := by
  rw [show a^2-A^2=(a-A)*(a+A) by ring,abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_add_le a A) (abs_nonneg _)

/-- The source's mass term retains massRatio^2=1/4. -/
theorem original_mass_entry_error (alpha beta r A B R H : ℝ)
    (ea eb er eh : ℝ)
    (ha : |alpha-A| ≤ ea) (hb : |beta-B| ≤ eb) (hr : |r-R| ≤ er)
    (hR : |R| ≤ 2) (hr0 : |r| ≤ 6/5) (hbeta : |beta| ≤ 500)
    (hpoly : |H+A+(1/4+R^2)*B| ≤ eh) :
    |-alpha-(1/4+r^2)*beta-H| ≤ ea+5*eb+2000*er+eh := by
  have ea0 : 0 ≤ ea := (abs_nonneg _).trans ha
  have eb0 : 0 ≤ eb := (abs_nonneg _).trans hb
  have er0 : 0 ≤ er := (abs_nonneg _).trans hr
  have hh : |(1/4+r^2)*beta-(1/4+R^2)*B| ≤ 2000*er+5*eb := by
    have hm := scalar_product_error (1/4+r^2) beta (1/4+R^2) B
    have hsq : |r^2-R^2| ≤ 4*er := by
      have h := scalar_square_error r R
      calc
        _ ≤ |r-R| * (|r|+|R|) := h
        _ ≤ er*4 := mul_le_mul hr (by linarith) (by positivity) er0
        _ = _ := by ring
    have hR2 : |(1/4:ℝ)+R^2| ≤ 5 := by
      rw [abs_of_nonneg (by positivity)]
      nlinarith [sq_abs R,abs_nonneg R]
    have hs : |(1/4:ℝ)+r^2-(1/4+R^2)| ≤ 4*er := by
      simpa only [add_sub_add_left_eq_sub] using hsq
    have hp1 := mul_le_mul hs hbeta (abs_nonneg beta) (by positivity : 0 ≤ 4*er)
    have hp2 := mul_le_mul hR2 hb (abs_nonneg (beta-B)) (by norm_num : (0:ℝ) ≤ 5)
    exact hm.trans (by nlinarith [hp1,hp2])
  have hid : -alpha-(1/4+r^2)*beta-H=
      -(alpha-A)-((1/4+r^2)*beta-(1/4+R^2)*B)-(H+A+(1/4+R^2)*B) := by ring
  rw [hid]
  calc
    _ ≤ |-(alpha-A)-((1/4+r^2)*beta-(1/4+R^2)*B)|+|H+A+(1/4+R^2)*B| := abs_sub _ _
    _ ≤ (|alpha-A|+|(1/4+r^2)*beta-(1/4+R^2)*B|)+|H+A+(1/4+R^2)*B| :=
      add_le_add (by simpa only [abs_neg] using abs_sub (-(alpha-A)) ((1/4+r^2)*beta-(1/4+R^2)*B)) le_rfl
    _ ≤ _ := by linarith [ha,hh,hpoly]

end Mukanov

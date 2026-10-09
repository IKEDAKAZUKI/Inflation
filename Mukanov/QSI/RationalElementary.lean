import Mukanov.QSI.RationalBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.Trigonometric

namespace Mukanov

lemma rationalBound_inv_neg {a b x l u : ℝ} (hx : RationalBound a b x)
    (hb : b < 0) (hl : l ≤ 1/b) (hu : 1/a ≤ u) : RationalBound l u (1/x) := by
  have hn : RationalBound (-b) (-a) (-x) := ⟨neg_le_neg hx.2,neg_le_neg hx.1⟩
  have h := rationalBound_inv_pos hn (neg_pos.mpr hb) (l := -u) (u := -l)
    (by rw [div_neg]; linarith only [hu]) (by rw [div_neg]; linarith only [hl])
  rw [div_neg] at h
  constructor <;> linarith only [h.1,h.2]

lemma rationalBound_widen {a b l u x : ℝ} (h : RationalBound a b x)
    (hl : l ≤ a) (hu : b ≤ u) : RationalBound l u x := ⟨hl.trans h.1,h.2.trans hu⟩

lemma rationalBound_of_error {a b l u x y e : ℝ} (hy : RationalBound a b y)
    (he : |x-y| ≤ e) (hl : l ≤ a-e) (hu : b+e ≤ u) : RationalBound l u x := by
  have h := abs_le.mp he
  constructor <;> linarith only [hy.1,hy.2,h.1,h.2,hl,hu]

noncomputable def logRatioPolynomial (x : ℝ) (n : ℕ) : ℝ :=
  2*∑ k ∈ Finset.range n, x^(2*k+1)/(2*k+1)

lemma rationalBound_log_ratio {x l u : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) (n : ℕ)
    (hl : l ≤ logRatioPolynomial x n)
    (hu : logRatioPolynomial x n+2*(x^(2*n+1)/(1-x^2)) ≤ u) :
    RationalBound l u (Real.log ((1+x)/(1-x))) := by
  have hlo := Real.sum_range_le_log_div h0 h1 n
  have hhi := Real.log_div_le_sum_range_add h0 h1 n
  unfold logRatioPolynomial at hl hu
  constructor <;> linarith only [hlo,hhi,hl,hu]

lemma log_thirtytwo : Real.log 32=5*Real.log 2 := by
  have h := Real.log_pow (2:ℝ) 5
  norm_num at h
  exact h

lemma log_twenty : Real.log 20=4*Real.log 2+Real.log (5/4) := by
  have h := Real.log_mul (show (16:ℝ) ≠ 0 by norm_num) (show (5/4:ℝ) ≠ 0 by norm_num)
  have hp := Real.log_pow (2:ℝ) 4
  norm_num at h hp
  linarith only [h,hp]

lemma positive_rpow_exp (x a : ℝ) (hx : 0 < x) : x^a=Real.exp (a*Real.log x) := by
  rw [Real.rpow_def_of_pos hx,mul_comm]

noncomputable def trigCos7 (x : ℝ) : ℝ := 1-x^2/2+x^4/24-x^6/720
noncomputable def trigSin7 (x : ℝ) : ℝ := x-x^3/6+x^5/120-x^7/5040

/-- Taylor enclosures of real sine and cosine are projections of the actual
complex exponential remainder, not externally evaluated trigonometric values. -/
theorem trigTaylor7_error {x : ℝ} (hx : |x| ≤ 1) :
    |Real.cos x-trigCos7 x| ≤ 2*|x|^8/(Nat.factorial 8 : ℝ) ∧
    |Real.sin x-trigSin7 x| ≤ 2*|x|^8/(Nat.factorial 8 : ℝ) := by
  have hnorm : ‖(x:ℂ)*Complex.I‖=|x| := by simp [Complex.norm_real,Real.norm_eq_abs]
  have h := Complex.exp_bound' (x := (x:ℂ)*Complex.I) (n := 8) (by rw [hnorm]; norm_num; linarith)
  have he : Complex.exp ((x:ℂ)*Complex.I)-
      ∑ k ∈ Finset.range 8, ((x:ℂ)*Complex.I)^k/(k.factorial : ℂ) =
      ((Real.cos x-trigCos7 x : ℝ) : ℂ)+((Real.sin x-trigSin7 x : ℝ) : ℂ)*Complex.I := by
    rw [Complex.exp_mul_I]
    norm_num [Finset.sum_range_succ,Nat.factorial,trigCos7,trigSin7,Complex.ofReal_cos,
      Complex.ofReal_sin,mul_pow,Complex.I_sq,Complex.I_pow_four]
    push_cast
    ring_nf
    norm_num [Complex.I_sq,show Complex.I^3 = -Complex.I by rw [pow_succ,Complex.I_sq]; ring]
    <;> ring
  have hre := Complex.abs_re_le_norm (Complex.exp ((x:ℂ)*Complex.I)-
      ∑ k ∈ Finset.range 8, ((x:ℂ)*Complex.I)^k/(k.factorial : ℂ))
  have him := Complex.abs_im_le_norm (Complex.exp ((x:ℂ)*Complex.I)-
      ∑ k ∈ Finset.range 8, ((x:ℂ)*Complex.I)^k/(k.factorial : ℂ))
  rw [he,hnorm] at h
  rw [he] at hre him
  simp only [Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,mul_zero,mul_one,zero_mul,
    add_zero,zero_add,sub_zero] at hre him
  constructor <;> linarith only [hre,him,h]

lemma sin_order_shift (nu : ℝ) : Real.sin (Real.pi*nu)= -Real.cos (Real.pi*(nu-3/2)) := by
  have he : Real.pi*nu=(Real.pi*(nu-3/2)+Real.pi/2)+Real.pi := by ring
  rw [he,Real.sin_add_pi,Real.sin_add_pi_div_two]

lemma cos_order_shift (nu : ℝ) : Real.cos (Real.pi*nu)=Real.sin (Real.pi*(nu-3/2)) := by
  have he : Real.pi*nu=(Real.pi*(nu-3/2)+Real.pi/2)+Real.pi := by ring
  rw [he,Real.cos_add_pi,Real.cos_add_pi_div_two,neg_neg]

end Mukanov

namespace Mukanov

lemma one_twentieth_rpow (a : ℝ) : (1/20 : ℝ)^a=Real.exp (-a*Real.log 20) := by
  rw [positive_rpow_exp _ a (by norm_num),one_div,Real.log_inv]
  congr 1
  ring

theorem trigTaylor7_error_of_le {x r : ℝ} (hx : |x| ≤ r) (hr : r ≤ 1) :
    |Real.cos x-trigCos7 x| ≤ 2*r^8/(Nat.factorial 8 : ℝ) ∧
    |Real.sin x-trigSin7 x| ≤ 2*r^8/(Nat.factorial 8 : ℝ) := by
  have h := trigTaylor7_error (hx.trans hr)
  have hp := pow_le_pow_left₀ (abs_nonneg x) hx 8
  have hb : 2*|x|^8/(Nat.factorial 8 : ℝ) ≤ 2*r^8/(Nat.factorial 8 : ℝ) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by norm_num)) (by positivity)
  exact ⟨h.1.trans hb,h.2.trans hb⟩

end Mukanov

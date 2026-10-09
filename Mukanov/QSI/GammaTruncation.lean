import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

namespace Mukanov
open MeasureTheory Set Filter Topology

noncomputable def gammaExpPolynomial (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, (-x)^k/(k.factorial : ℝ)
noncomputable def gammaFiniteApprox (T : ℝ) (n : ℕ) (a : ℝ) : ℝ :=
  T^a*∑ k ∈ Finset.range n, (-T)^k/((k.factorial : ℝ)*(a+k))

/-- A uniform exponential remainder from the actual complex exponential series. -/
theorem gammaExpPolynomial_error {T x : ℝ} (hx : 0 ≤ x) (hxT : x ≤ T)
    (n : ℕ) (hn : T/(n+1 : ℕ) ≤ 1/2) :
    |Real.exp (-x)-gammaExpPolynomial n x| ≤ 2*T^n/(n.factorial : ℝ) := by
  have hh : ‖(-x : ℂ)‖/(n+1 : ℕ) ≤ 1/2 := by
    simp only [norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx]
    exact (div_le_div_of_nonneg_right hxT (by positivity)).trans hn
  have h := Complex.exp_bound' (x := (-x : ℂ)) (n := n) hh
  have he : Complex.exp (-x)-∑ k ∈ Finset.range n, (-x : ℂ)^k/(k.factorial : ℂ) =
      ((Real.exp (-x)-gammaExpPolynomial n x : ℝ) : ℂ) := by
    simp [gammaExpPolynomial,Complex.ofReal_sub,Complex.ofReal_sum,Complex.ofReal_div,
      Complex.ofReal_pow,Complex.ofReal_neg,Complex.ofReal_exp]
  rw [he] at h
  simp only [Complex.norm_real,Real.norm_eq_abs,norm_neg,abs_of_nonneg hx] at h
  have hp := pow_le_pow_left₀ hx hxT n
  have hn0 : (0:ℝ) < n.factorial := by positivity
  calc
    _ ≤ x^n/(n.factorial : ℝ)*2 := h
    _ ≤ T^n/(n.factorial : ℝ)*2 := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hp hn0.le) (by norm_num)
    _ = _ := by ring

lemma gamma_rpow_integral {a T : ℝ} (ha : 0 < a) (hT : 0 ≤ T) :
    (∫ x in (0:ℝ)..T, x^(a-1))=T^a/a := by
  rw [integral_rpow (Or.inl (by linarith : (-1:ℝ) < a-1))]
  simp [sub_add_cancel,Real.zero_rpow ha.ne']

/-- Exactly integrate the finite polynomial against the Gamma weight. -/
theorem gammaFiniteApprox_integral {a T : ℝ} (ha : 0 < a) (hT : 0 < T) (n : ℕ) :
    (∫ x in (0:ℝ)..T, gammaExpPolynomial n x*x^(a-1))=gammaFiniteApprox T n a := by
  have hi (k : ℕ) : IntervalIntegrable (fun x : ℝ => ((-1:ℝ)^k/(k.factorial : ℝ))*x^(a+k-1)) volume 0 T :=
    (intervalIntegral.intervalIntegrable_rpow' (by have hk := Nat.cast_nonneg (α := ℝ) k; linarith)).const_mul _
  calc
    _ = ∫ x in (0:ℝ)..T, ∑ k ∈ Finset.range n, ((-1:ℝ)^k/(k.factorial : ℝ))*x^(a+k-1) := by
      apply intervalIntegral.integral_congr_Ioo_of_le hT.le
      intro x hx
      dsimp only
      unfold gammaExpPolynomial
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      have hp : x^k*x^(a-1)=x^(a+k-1) := by
        rw [← Real.rpow_natCast,← Real.rpow_add hx.1]
        congr 1
        ring
      rw [neg_pow]
      calc
        _ = ((-1:ℝ)^k/(k.factorial : ℝ))*(x^k*x^(a-1)) := by ring
        _ = _ := by rw [hp]
    _ = ∑ k ∈ Finset.range n, ((-1:ℝ)^k/(k.factorial : ℝ))*(T^(a+k)/(a+k)) := by
      rw [intervalIntegral.integral_finsetSum (fun k _ => hi k)]
      apply Finset.sum_congr rfl
      intro k _
      rw [intervalIntegral.integral_const_mul]
      rw [gamma_rpow_integral (by have hk := Nat.cast_nonneg (α := ℝ) k; linarith) hT.le]
    _ = gammaFiniteApprox T n a := by
      unfold gammaFiniteApprox
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [Real.rpow_add hT,Real.rpow_natCast,neg_pow]
      simp only [div_eq_mul_inv,mul_inv]
      ring

/-- A polynomial-exponential tail is integrated exactly. -/
lemma gamma_linear_exp_tail {T : ℝ} (hT : 0 ≤ T) :
    (∫ x in Ioi T, x*Real.exp (-x))=(T+1)*Real.exp (-T) := by
  have hi : IntegrableOn (fun x : ℝ => x*Real.exp (-x)) (Ioi (0:ℝ)) := by
    simpa [mul_comm,show (2:ℝ)-1=1 by norm_num] using (Real.GammaIntegral_convergent (show (0:ℝ) < 2 by norm_num))
  have hd (x : ℝ) : HasDerivAt (fun t => -((t+1)*Real.exp (-t))) (x*Real.exp (-x)) x := by
    have h := (((hasDerivAt_id x).add_const 1).mul (hasDerivAt_id x).neg.exp).neg
    convert! h using 1 <;> simp only [id_eq,Pi.mul_apply,Pi.neg_apply] <;> ring
  have ht : Tendsto (fun x : ℝ => -((x+1)*Real.exp (-x))) atTop (𝓝 0) := by
    have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).add
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0)).neg
    simpa [add_mul] using h
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => hd x)
    (hi.mono_set (Ioi_subset_Ioi hT)) ht
  simpa using h

end Mukanov

namespace Mukanov
open MeasureTheory Set Filter Topology

/-- Integrating the analytic exponential remainder against the exact positive
Gamma weight. The singular but integrable endpoint at zero is retained. -/
theorem gamma_weighted_polynomial_error {a T : ℝ} (ha : 0 < a) (hT : 0 < T)
    (n : ℕ) (hn : T/(n+1 : ℕ) ≤ 1/2) :
    |(∫ x in (0:ℝ)..T, Real.exp (-x)*x^(a-1))-gammaFiniteApprox T n a| ≤
      (2*T^n/(n.factorial : ℝ))*(T^a/a) := by
  have hw : IntervalIntegrable (fun x : ℝ => x^(a-1)) volume 0 T :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hc : Continuous (gammaExpPolynomial n) := by unfold gammaExpPolynomial; fun_prop
  have hf := hw.continuousOn_mul (by fun_prop : ContinuousOn (fun x : ℝ => Real.exp (-x)) (uIcc 0 T))
  have hp := hw.continuousOn_mul hc.continuousOn
  rw [← gammaFiniteApprox_integral ha hT]
  rw [← intervalIntegral.integral_sub hf hp]
  calc
    _ ≤ ∫ x in (0:ℝ)..T, |Real.exp (-x)*x^(a-1)-gammaExpPolynomial n x*x^(a-1)| :=
      intervalIntegral.abs_integral_le_integral_abs hT.le
    _ ≤ ∫ x in (0:ℝ)..T, (2*T^n/(n.factorial : ℝ))*x^(a-1) := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo hT.le (hf.sub hp).abs (hw.const_mul _)
      intro x hx
      rw [← sub_mul,abs_mul,abs_of_nonneg (Real.rpow_nonneg hx.1.le _)]
      exact mul_le_mul_of_nonneg_right (gammaExpPolynomial_error hx.1.le hx.2.le n hn)
        (Real.rpow_nonneg hx.1.le _)
    _ = _ := by rw [intervalIntegral.integral_const_mul,gamma_rpow_integral ha hT.le]

/-- A rigorous upper tail bound for the actual Gamma integral. -/
theorem gamma_tail_bound {a T : ℝ} (ha : 0 < a) (ha2 : a ≤ 2) (hT : 1 ≤ T) :
    0 ≤ (∫ x in Ioi T, Real.exp (-x)*x^(a-1)) ∧
      (∫ x in Ioi T, Real.exp (-x)*x^(a-1)) ≤ (T+1)*Real.exp (-T) := by
  have ht0 : 0 ≤ T := le_trans (by norm_num) hT
  have hi := (Real.GammaIntegral_convergent ha).mono_set (Ioi_subset_Ioi ht0)
  have hj : IntegrableOn (fun x : ℝ => x*Real.exp (-x)) (Ioi T) := by
    have h := (Real.GammaIntegral_convergent (show (0:ℝ)<2 by norm_num)).mono_set (Ioi_subset_Ioi ht0)
    simpa [mul_comm,show (2:ℝ)-1=1 by norm_num] using h
  constructor
  · apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (ht0.trans hx.le) _)
  · rw [← gamma_linear_exp_tail ht0]
    apply setIntegral_mono_on hi hj measurableSet_Ioi
    intro x hx
    have hx1 : 1 ≤ x := hT.trans hx.le
    have hr : x^(a-1) ≤ x := by
      simpa using Real.rpow_le_rpow_of_exponent_le hx1 (show a-1 ≤ 1 by linarith)
    calc
      _ ≤ Real.exp (-x)*x := mul_le_mul_of_nonneg_left hr (Real.exp_pos _).le
      _ = _ := mul_comm _ _

/-- Gamma enclosure from its canonical integral and a finite exponential
polynomial. No Stirling remainder, numerical oracle or Gamma approximation
is assumed as a new axiom. -/
theorem gamma_finite_enclosure {a T : ℝ} (ha : 1/2 ≤ a) (ha2 : a ≤ 2) (hT : 1 ≤ T)
    (n : ℕ) (hn : T/(n+1 : ℕ) ≤ 1/2) :
    |Real.Gamma a-gammaFiniteApprox T n a| ≤
      4*T^(n+2)/(n.factorial : ℝ)+(T+1)*Real.exp (-T) := by
  have ha0 : 0 < a := by linarith
  have ht0 : 0 < T := by linarith
  have hf := Real.GammaIntegral_convergent ha0
  have hs := intervalIntegral.integral_interval_add_Ioi hf (hf.mono_set (Ioi_subset_Ioi ht0.le))
  rw [← Real.Gamma_eq_integral ha0] at hs
  have hp := gamma_weighted_polynomial_error ha0 ht0 n hn
  have htail := gamma_tail_bound ha0 ha2 hT
  have hpow : T^a ≤ T^2 := by simpa using Real.rpow_le_rpow_of_exponent_le hT ha2
  have hweight : T^a/a ≤ 2*T^2 := by
    apply (div_le_iff₀ ha0).mpr
    have hm := mul_nonneg (sq_nonneg T) (show 0 ≤ 2*a-1 by linarith)
    nlinarith only [hpow,hm]
  have hp' : (2*T^n/(n.factorial : ℝ))*(T^a/a) ≤ 4*T^(n+2)/(n.factorial : ℝ) := by
    calc
      _ ≤ (2*T^n/(n.factorial : ℝ))*(2*T^2) :=
        mul_le_mul_of_nonneg_left hweight (by positivity)
      _ = _ := by rw [pow_add]; ring
  have he : Real.Gamma a-gammaFiniteApprox T n a =
      ((∫ x in (0:ℝ)..T, Real.exp (-x)*x^(a-1))-gammaFiniteApprox T n a)+
        (∫ x in Ioi T, Real.exp (-x)*x^(a-1)) := by linarith only [hs]
  rw [he]
  calc
    _ ≤ |(∫ x in (0:ℝ)..T, Real.exp (-x)*x^(a-1))-gammaFiniteApprox T n a|+
      |∫ x in Ioi T, Real.exp (-x)*x^(a-1)| := abs_add_le _ _
    _ ≤ _ := by rw [abs_of_nonneg htail.1]; exact add_le_add (hp.trans hp') htail.2

end Mukanov

namespace Mukanov

lemma gamma_exp_one_lower : (5/2 : ℝ) ≤ Real.exp 1 := by
  have h := Real.exp_bound (x := (1:ℝ)) (n := 4) (by norm_num) (by norm_num)
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  have hh := (abs_le.mp h).1
  linarith only [hh]

lemma gamma_exp_minus32_upper : Real.exp (-(32:ℝ)) ≤ (2/5 : ℝ)^32 := by
  have he : Real.exp (-(1:ℝ)) ≤ (2/5 : ℝ) := by
    have h := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 5/2) gamma_exp_one_lower
    simpa [one_div,Real.exp_neg] using h
  calc
    _ = (Real.exp (-(1:ℝ)))^32 := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le he 32

/-- Canonical Gamma enclosure with a finite rational remainder. -/
theorem gamma_benchmark_truncation {a : ℝ} (ha : 1/2 ≤ a) (ha2 : a ≤ 2) :
    |Real.Gamma a-gammaFiniteApprox 32 128 a| ≤ (1/100000000000 : ℝ) := by
  have h := gamma_finite_enclosure ha ha2 (by norm_num : (1:ℝ) ≤ 32)
    128 (by norm_num)
  have hr : (4*(32:ℝ)^(128+2)/(Nat.factorial 128 : ℝ)+
      ((32:ℝ)+1)*(2/5 : ℝ)^32) ≤ 1/100000000000 := by norm_num [Nat.factorial]
  have he := gamma_exp_minus32_upper
  linarith only [h,hr,he]

end Mukanov

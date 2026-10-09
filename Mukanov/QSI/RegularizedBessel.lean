import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.RealDeriv

namespace Mukanov
open Complex FormalMultilinearSeries
open scoped ENNReal

/-- Reciprocal-Gamma coefficients of the canonical regularized 0F1. -/
noncomputable def gamma0F1Coeff (a : ℂ) (n : ℕ) : ℂ :=
  (n.factorial : ℂ)⁻¹ * (Complex.Gamma (a+n))⁻¹

noncomputable def gamma0F1 (a z : ℂ) : ℂ := Complex.regularizedHGFun 0 {a} z

lemma gamma0F1_series_coeff (a : ℂ) (n : ℕ) :
    (Complex.regularizedHGFunSeries 0 {a}).coeff n=gamma0F1Coeff a n := by
  simp [Complex.regularizedHGFunCoeff,gamma0F1Coeff,mul_inv,mul_comm]

lemma gamma0F1_series_apply (a z : ℂ) (n : ℕ) :
    Complex.regularizedHGFunSeries 0 {a} n (fun _ => z)=gamma0F1Coeff a n*z^n := by
  rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff,gamma0F1_series_coeff]
  simp [mul_comm]

lemma gamma0F1_radius (a : ℂ) : (Complex.regularizedHGFunSeries 0 {a}).radius=⊤ :=
  Complex.radius_regularizedHGFunSeries_eq_top (by simp)

lemma gamma0F1_hasSum (a z : ℂ) : HasSum (fun n => gamma0F1Coeff a n*z^n) (gamma0F1 a z) := by
  have h := (Complex.regularizedHGFunSeries 0 {a}).hasSum
    (x := z) (by simp [gamma0F1_radius])
  simpa only [gamma0F1_series_apply,gamma0F1,Complex.regularizedHGFun] using h

lemma gamma0F1_zero (a : ℂ) : gamma0F1 a 0=(Complex.Gamma a)⁻¹ := by
  rw [← (gamma0F1_hasSum a 0).tsum_eq,tsum_eq_single (0:ℕ) (fun n hn => by simp [zero_pow hn])]
  simp [gamma0F1Coeff]

lemma gamma0F1Coeff_deriv (a : ℂ) (n : ℕ) :
    (n+1 : ℂ)*gamma0F1Coeff a (n+1)=gamma0F1Coeff (a+1) n := by
  have hn : (n+1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  simp [gamma0F1Coeff,Nat.factorial_succ,mul_inv,add_assoc,add_comm,add_left_comm,mul_assoc,mul_left_comm,mul_comm,hn]

/-- Derivative of the actual convergent library power series. -/
theorem gamma0F1_hasDerivAt (a z : ℂ) : HasDerivAt (gamma0F1 a) (gamma0F1 (a+1) z) z := by
  let p := Complex.regularizedHGFunSeries 0 {a}
  have hr : ‖z‖ₑ < p.radius := by simp [p,gamma0F1_radius]
  have hd := p.hasFDerivAt_sum hr
  have hs := (ContinuousLinearMap.apply ℂ ℂ (1:ℂ)).hasSum
    (p.derivSeries.hasSum (x := z) (by
      simpa using (show ‖z‖ₑ < p.derivSeries.radius from hr.trans_le p.radius_le_radius_derivSeries)))
  have he (n : ℕ) : (p.derivSeries n (fun _ => z)) 1=gamma0F1Coeff (a+1) n*z^n := by
    rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff]
    simp only [ContinuousLinearMap.smul_apply,FormalMultilinearSeries.derivSeries_coeff_one,
      p,gamma0F1_series_coeff,nsmul_eq_mul,smul_eq_mul,Nat.cast_add,Nat.cast_one]
    rw [gamma0F1Coeff_deriv]
    ring
  have ht : HasSum (fun n => gamma0F1Coeff (a+1) n*z^n) ((p.derivSeries.sum z) 1) := by
    simpa only [ContinuousLinearMap.apply_apply,he] using hs
  have hv := ht.unique (gamma0F1_hasSum (a+1) z)
  rw [← hv]
  exact hd.hasDerivAt

end Mukanov

namespace Mukanov
open Complex

lemma gamma0F1Coeff_recurrence (a : ℂ) (n : ℕ) :
    gamma0F1Coeff a (n+1)=a*gamma0F1Coeff (a+1) (n+1)+gamma0F1Coeff (a+2) n := by
  have hn : (n+1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hg := Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (a+(n+1))
  simp only [gamma0F1Coeff,Nat.cast_add,Nat.cast_one]
  rw [hg]
  simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_inv]
  have he : a+(n+1)+1 = a+1+(n+1) := by ring
  have he' : a+(n+1)+1 = a+2+n := by ring
  rw [← he,← he']
  field_simp
  <;> ring

/-- Contiguous relation for canonical regularized 0F1, including Gamma poles. -/
theorem gamma0F1_contiguous (a z : ℂ) : gamma0F1 a z=a*gamma0F1 (a+1) z+z*gamma0F1 (a+2) z := by
  have ha := gamma0F1_hasSum a z
  have hb := gamma0F1_hasSum (a+1) z
  have hc := gamma0F1_hasSum (a+2) z
  have he : gamma0F1 a z-a*gamma0F1 (a+1) z = z*gamma0F1 (a+2) z := by
    have h := ha.sub (hb.mul_left a)
    have hzero : gamma0F1Coeff a 0*z^0-a*(gamma0F1Coeff (a+1) 0*z^0)=0 := by
      simp [gamma0F1Coeff,Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one a]
    have htail := (hasSum_nat_add_iff' 1).mpr h
    simp only [Finset.sum_range_one,hzero,sub_zero] at htail
    have hc' := hc.mul_left z
    apply htail.unique
    convert! hc' using 1
    funext n
    rw [gamma0F1Coeff_recurrence]
    simp only [pow_succ]
    ring
  linear_combination he

noncomputable def real0F1 (a x : ℝ) : ℝ := (gamma0F1 a x).re

lemma gamma0F1Coeff_ofReal (a : ℝ) (n : ℕ) :
    gamma0F1Coeff a n=((n.factorial : ℝ)⁻¹*(Real.Gamma (a+n))⁻¹ : ℝ) := by
  have he : (a:ℂ)+(n:ℂ)=((a+n:ℝ):ℂ) := by push_cast; rfl
  simp only [gamma0F1Coeff,he,Complex.Gamma_ofReal,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast]

lemma real0F1_hasSum (a x : ℝ) :
    HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹*(Real.Gamma (a+n))⁻¹*x^n) (real0F1 a x) := by
  have h := Complex.reCLM.hasSum (gamma0F1_hasSum a x)
  simpa [gamma0F1Coeff_ofReal,real0F1,← Complex.ofReal_pow] using h

lemma real0F1_ofReal (a x : ℝ) : (real0F1 a x : ℂ)=gamma0F1 a x := by
  have h := Complex.ofRealCLM.hasSum (real0F1_hasSum a x)
  have he : HasSum (fun n => gamma0F1Coeff a n*(x:ℂ)^n) (real0F1 a x : ℂ) := by
    simpa [gamma0F1Coeff_ofReal] using h
  exact he.unique (gamma0F1_hasSum a x)

@[simp] theorem real0F1_zero (a : ℝ) : real0F1 a 0=(Real.Gamma a)⁻¹ := by
  simp [real0F1,gamma0F1_zero,Complex.Gamma_ofReal]

theorem real0F1_hasDerivAt (a x : ℝ) : HasDerivAt (real0F1 a) (real0F1 (a+1) x) x := by
  convert! (gamma0F1_hasDerivAt a x).real_of_complex using 1 <;> simp [real0F1]

theorem real0F1_contiguous (a x : ℝ) : real0F1 a x=a*real0F1 (a+1) x+x*real0F1 (a+2) x := by
  have h := gamma0F1_contiguous (a:ℂ) (x:ℂ)
  rw [← real0F1_ofReal a x] at h
  have h1 : (a:ℂ)+1=(a+1:ℝ) := by simp
  have h2 : (a:ℂ)+2=(a+2:ℝ) := by simp
  rw [h1,h2,← real0F1_ofReal (a+1) x,← real0F1_ofReal (a+2) x] at h
  exact_mod_cast h

end Mukanov

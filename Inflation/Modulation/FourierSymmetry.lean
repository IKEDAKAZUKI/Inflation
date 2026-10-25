import Inflation.Modulation.PairedEndpointWatson
import Inflation.Modulation.ActualAdjoint

/-! Exact conversion between the full physical Fourier moments and the
endpoint half-integrals. Reflection uses the proved real odd solution. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Modulation
open MeasureTheory Set Filter Topology ComplexConjugate

def positiveFourierHalf (r M : ℝ) (n : ℕ) (x : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..1,fourierIntegrand (normalizedLegendreCurve r M).value n x t

theorem actualFourierIntegrand_reflection (r M : ℝ) (hr : r ≠ 0) (n : ℕ) (x t : ℝ)
    (ht : t ∈ Ioo (-1 : ℝ) 1) :
    fourierIntegrand (normalizedLegendreCurve r M).value n x (-t)=
      -conj (fourierIntegrand (normalizedLegendreCurve r M).value n x t) := by
  have hrval : conj ((normalizedLegendreCurve r M).value t)=(normalizedLegendreCurve r M).value t := by
    rw [← normalizedLegendreCurve_real r M t ht]
    simp
  have hodd := (normalizedLegendreCurve_odd r M hr ht).1
  unfold fourierIntegrand
  rw [hodd]
  simp only [map_mul,map_pow,Complex.conj_I,Complex.conj_ofReal,← Complex.exp_conj,
    Complex.ofReal_neg,Complex.ofReal_mul,hrval]
  ring_nf

theorem actualFourier_half_identity (r M : ℝ) (hr : r ≠ 0) (n : ℕ) (x : ℝ) :
    fourierMoment (normalizedLegendreCurve r M).value n x=
      positiveFourierHalf r M n x-conj (positiveFourierHalf r M n x) := by
  let f := fourierIntegrand (normalizedLegendreCurve r M).value n x
  have hf : IntegrableOn f (Icc (-1 : ℝ) 1) volume :=
    fourier_moment_integrable _ (normalizedLegendreCurve_integrable r M hr) n x
  have hL : IntervalIntegrable f volume (-1) 0 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr
      (hf.mono_set (by intro t ht;constructor;exact ht.1;linarith [ht.2]))
  have hR : IntervalIntegrable f volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr
      (hf.mono_set (by intro t ht;constructor;linarith [ht.1];exact ht.2))
  have hnegative : (∫ t in (-1 : ℝ)..0,f t)= -conj (∫ t in (0 : ℝ)..1,f t) := by
    have he := intervalIntegral.integral_comp_neg f (a := (0 : ℝ)) (b := 1)
    norm_num only [neg_zero] at he
    rw [← he]
    calc
      _ = ∫ t in (0 : ℝ)..1,-conj (f t) := by
        apply intervalIntegral.integral_congr_ae'
        · filter_upwards [volume.ae_ne (1 : ℝ)] with t ht1
          intro ht
          exact actualFourierIntegrand_reflection r M hr n x t
            ⟨by linarith [ht.1],lt_of_le_of_ne ht.2 ht1⟩
        · filter_upwards with t ht
          exact False.elim (by linarith [ht.1,ht.2])
      _ = _ := by rw [intervalIntegral.integral_neg,intervalIntegral.intervalIntegral_conj]
  have hfull : fourierMoment (normalizedLegendreCurve r M).value n x=∫ t in (-1 : ℝ)..1,f t := by
    rw [intervalIntegral.integral_of_le (by norm_num),← integral_Icc_eq_integral_Ioc]
    rfl
  rw [hfull,← intervalIntegral.integral_add_adjacent_intervals hL hR,hnegative]
  change -conj (positiveFourierHalf r M n x)+positiveFourierHalf r M n x=_
  ring

/-- Each full derivative moment is purely imaginary, as follows from the
same real odd input function. -/
theorem physicalFourierJet_half (r m : ℝ) (hr : r ≠ 0) (n : ℕ) (x : ℝ) :
    physicalFourierJet r m n x=2*(positiveFourierHalf r (physicalMassSq r m) n x).im := by
  unfold physicalFourierJet
  rw [actualFourier_half_identity r _ hr]
  simp only [Complex.sub_im,Complex.conj_im]
  ring

def endpointMonomialData (n : ℕ) : EndpointSmooth :=
  if n=0 then EndpointSmooth.polynomial 1 0 0 else
  if n=1 then EndpointSmooth.polynomial 1 (-1) 0 else
  if n=2 then EndpointSmooth.polynomial 1 (-2) 1 else
  EndpointSmooth.polynomial 0 0 0

/-- Exact half-integral substitution for an arbitrary derivative moment. -/
theorem positiveFourierHalf_substitution (r M : ℝ) (n : ℕ) (x : ℝ) :
    positiveFourierHalf r M n x=
      Complex.I^n*Complex.exp (Complex.I*x)*
      oscIntegral (Icc (0 : ℝ) 1)
        (fun z : ℝ => (1-(z : ℂ))^n*(normalizedLegendreCurve r M).value (1-z)) x := by
  let f := fourierIntegrand (normalizedLegendreCurve r M).value n x
  have he := intervalIntegral.integral_comp_sub_left f (a := (0 : ℝ)) (b := 1) 1
  norm_num only [sub_self,sub_zero] at he
  unfold positiveFourierHalf
  rw [← he]
  have hpoint (z : ℝ) : f (1-z)=Complex.I^n*Complex.exp (Complex.I*x)*
      (((1-(z : ℂ))^n*(normalizedLegendreCurve r M).value (1-z))*oscKernel x z) := by
    dsimp [f,fourierIntegrand,oscKernel]
    rw [mul_pow]
    have hex : Complex.I*((x*(1-z) : ℝ) : ℂ)=Complex.I*x+(-Complex.I*x*z) := by push_cast;ring
    rw [hex,Complex.exp_add]
    push_cast
    ring
  simp_rw [hpoint]
  rw [intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_of_le (by norm_num),← integral_Icc_eq_integral_Ioc]
  rfl

/-- Polynomial moments are recombined before applying endpoint asymptotics. -/
theorem fourierHalf_linear_combination (r M : ℝ) (hr : r ≠ 0) (x : ℝ) :
    positiveFourierHalf r M 0 x+positiveFourierHalf r M 2 x=
      Complex.exp (Complex.I*x)*oscIntegral (Icc (0 : ℝ) 1)
        (pairedEndpoint1 r M (EndpointSmooth.polynomial 2 (-1) 0)) x ∧
    positiveFourierHalf r M 1 x+positiveFourierHalf r M 3 x=
      Complex.I*Complex.exp (Complex.I*x)*oscIntegral (Icc (0 : ℝ) 1)
        (pairedEndpoint1 r M (EndpointSmooth.polynomial 2 (-3) 1)) x := by
  have hh : IntegrableOn (normalizedLegendreCurve r M).value (Icc (-1 : ℝ) 1) volume :=
    normalizedLegendreCurve_integrable r M hr
  have hint (n : ℕ) : IntegrableOn
      (fun z : ℝ => (1-(z : ℂ))^n*(normalizedLegendreCurve r M).value (1-z)) (Icc (0 : ℝ) 1) := by
    have hc : ContinuousOn (fun z : ℝ => (1-(z : ℂ))^n) (Icc (0 : ℝ) 1) := by fun_prop
    have hf : IntegrableOn (fun z : ℝ => (normalizedLegendreCurve r M).value (1-z)) (Icc (0 : ℝ) 1) := by
      have hi : IntervalIntegrable (normalizedLegendreCurve r M).value volume 0 1 :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr
          (hh.mono_set (by intro z hz;constructor;linarith [hz.1];exact hz.2))
      have ht := hi.comp_sub_left 1
      norm_num only [sub_zero,sub_self] at ht
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mp ht.symm
    have h := hf.mul_continuousOn hc isCompact_Icc
    simpa only [mul_comm] using h
  constructor
  · rw [positiveFourierHalf_substitution,positiveFourierHalf_substitution]
    simp only [pow_zero,one_mul,Complex.I_sq,neg_one_mul]
    simp only [neg_mul, ← sub_eq_add_neg]
    rw [← mul_sub]
    have he : (fun z : ℝ => (1-(z : ℂ))^0*(normalizedLegendreCurve r M).value (1-z)-
        (1-(z : ℂ))^2*(normalizedLegendreCurve r M).value (1-z))=
        pairedEndpoint1 r M (EndpointSmooth.polynomial 2 (-1) 0) := by
      funext z
      rw [pairedEndpoint1_value]
      dsimp [EndpointSmooth.polynomial]
      ring
    unfold oscIntegral
    rw [← integral_sub (by simpa only [IntegrableOn,pow_zero,one_mul] using oscIntegral_integrable _ _ (hint 0) x) (by simpa only [IntegrableOn] using oscIntegral_integrable _ _ (hint 2) x)]
    apply congrArg (fun z : ℂ => Complex.exp (Complex.I*x)*z)
    apply integral_congr_ae
    filter_upwards with z
    have hz := congrFun he z
    linear_combination oscKernel x z*hz
  · rw [positiveFourierHalf_substitution,positiveFourierHalf_substitution]
    have hI3 : Complex.I ^ 3 = -Complex.I := by
      calc
        _ = Complex.I ^ 2 * Complex.I := by ring
        _ = -Complex.I := by rw [Complex.I_sq]; ring
    rw [hI3]
    simp only [pow_one,neg_mul]
    simp only [← sub_eq_add_neg]
    rw [← mul_sub]
    have he : (fun z : ℝ => (1-(z : ℂ))*(normalizedLegendreCurve r M).value (1-z)-
        (1-(z : ℂ))^3*(normalizedLegendreCurve r M).value (1-z))=
        pairedEndpoint1 r M (EndpointSmooth.polynomial 2 (-3) 1) := by
      funext z
      rw [pairedEndpoint1_value]
      dsimp [EndpointSmooth.polynomial]
      ring
    unfold oscIntegral
    rw [← integral_sub (by simpa only [IntegrableOn,pow_one] using oscIntegral_integrable _ _ (hint 1) x)
      (by simpa only [IntegrableOn] using oscIntegral_integrable _ _ (hint 3) x)]
    apply congrArg (fun z : ℂ => Complex.I*Complex.exp (Complex.I*x)*z)
    apply integral_congr_ae
    filter_upwards with z
    have hz := congrFun he z
    linear_combination oscKernel x z*hz

end Inflation.Modulation

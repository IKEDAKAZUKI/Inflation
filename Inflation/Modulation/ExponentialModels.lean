import Inflation.Modulation.EndpointRemainders

/-! Explicit exponentially damped endpoint models and their true derivatives.
Their half-line integrals are Gamma values, and their tails are integrable. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Modulation
open MeasureTheory Set Filter Topology

def endpointModel0 (rho t : ℝ) : ℂ := imaginaryPower rho t*Complex.exp (-(t : ℂ))
def endpointModel01 (rho t : ℝ) : ℂ :=
  imaginaryPower rho t*(Complex.I*rho/t-1)*Complex.exp (-(t : ℂ))
def endpointModel1 (rho t : ℝ) : ℂ := (t : ℂ)*endpointModel0 rho t
def endpointModel11 (rho t : ℝ) : ℂ :=
  imaginaryPower rho t*((1+Complex.I*rho)-(t : ℂ))*Complex.exp (-(t : ℂ))
def endpointModel12 (rho t : ℝ) : ℂ :=
  imaginaryPower rho t*(Complex.I*rho*(1+Complex.I*rho)/t-2*(1+Complex.I*rho)+(t : ℂ))*
    Complex.exp (-(t : ℂ))

theorem endpointModel0_hasDerivAt (rho t : ℝ) (ht : 0<t) :
    HasDerivAt (endpointModel0 rho) (endpointModel01 rho t) t := by
  have he := ((hasDerivAt_id t).ofReal_comp.neg).cexp
  have h := (imaginaryPower_hasDerivAt rho t ht).mul he
  convert! h using 1
  dsimp [endpointModel01]
  simp only [mul_neg_one]
  ring

theorem endpointModel1_hasDerivAt (rho t : ℝ) (ht : 0<t) :
    HasDerivAt (endpointModel1 rho) (endpointModel11 rho t) t := by
  have h := (hasDerivAt_id t).ofReal_comp.mul (endpointModel0_hasDerivAt rho t ht)
  convert! h using 1
  dsimp [endpointModel0,endpointModel01,endpointModel11]

  field_simp [Complex.ofReal_ne_zero.mpr ht.ne']
  ; ring

theorem endpointModel11_hasDerivAt (rho t : ℝ) (ht : 0<t) :
    HasDerivAt (endpointModel11 rho) (endpointModel12 rho t) t := by
  have hz := (hasDerivAt_id t).ofReal_comp
  have he := hz.neg.cexp
  have hm := (hasDerivAt_const t (1+Complex.I*rho)).sub hz
  have h := ((imaginaryPower_hasDerivAt rho t ht).mul hm).mul he
  convert! h using 1
  dsimp [endpointModel12]

  field_simp [Complex.ofReal_ne_zero.mpr ht.ne']
  ; ring

@[simp] theorem endpointModel0_norm (rho t : ℝ) : ‖endpointModel0 rho t‖=Real.exp (-t) := by
  simp [endpointModel0,Complex.norm_exp]

@[simp] theorem endpointModel1_norm (rho t : ℝ) : ‖endpointModel1 rho t‖=|t| *Real.exp (-t) := by
  simp [endpointModel1,Complex.norm_real,Real.norm_eq_abs]

theorem endpointModel0_tends_zero (rho : ℝ) : Tendsto (endpointModel0 rho) atTop (𝓝 (0 : ℂ)) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [endpointModel0_norm,Function.comp_def] using Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot

theorem endpointModel1_tends_zero (rho : ℝ) : Tendsto (endpointModel1 rho) atTop (𝓝 (0 : ℂ)) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have he : (fun t : ℝ => ‖endpointModel1 rho t‖)=ᶠ[atTop] (fun t : ℝ => t*Real.exp (-t)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    simp only [endpointModel1_norm,abs_of_pos ht]
  apply (tendsto_congr' he).mpr
  simpa only [Real.rpow_one,one_mul,neg_mul] using
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 1 (by norm_num)

/-- A common real integrable tail majorant for both model derivatives. -/
theorem exponential_linear_tail_integrable (C : ℝ) :
    IntegrableOn (fun t : ℝ => (C+t)*Real.exp (-t)) (Ioi (1 : ℝ)) := by
  have h0 : IntegrableOn (fun t : ℝ => Real.exp (-t)) (Ioi (1 : ℝ)) := by
    simpa only [neg_one_mul] using integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ)<0) 1
  have h1 : IntegrableOn (fun t : ℝ => t*Real.exp (-t)) (Ioi (1 : ℝ)) := by
    have h := (Real.GammaIntegral_convergent (by norm_num : (0 : ℝ)<2)).mono_set
      (show Ioi (1 : ℝ)⊆Ioi (0 : ℝ) from fun t ht => lt_trans (by norm_num : (0 : ℝ)<1) ht)
    simpa only [show (2 : ℝ)-1=1 by norm_num,Real.rpow_one,mul_comm] using h
  have h := (h0.const_mul C).add h1
  simpa only [add_mul] using! h

theorem endpointModels_integrable_tail (rho : ℝ) :
    IntegrableOn (endpointModel0 rho) (Ioi (1 : ℝ)) ∧
    IntegrableOn (endpointModel01 rho) (Ioi (1 : ℝ)) ∧
    IntegrableOn (endpointModel1 rho) (Ioi (1 : ℝ)) ∧
    IntegrableOn (endpointModel11 rho) (Ioi (1 : ℝ)) ∧
    IntegrableOn (endpointModel12 rho) (Ioi (1 : ℝ)) := by
  let b : ℂ := Complex.I*rho
  have hp : ContinuousOn (imaginaryPower rho) (Ioi (1 : ℝ)) := fun t ht =>
    (imaginaryPower_hasDerivAt rho t (lt_trans (by norm_num) ht)).continuousAt.continuousWithinAt
  have hi : ContinuousOn (fun t : ℝ => ((t : ℂ)⁻¹)) (Ioi (1 : ℝ)) := fun t ht =>
    (Complex.continuous_ofReal.continuousAt.inv₀ (Complex.ofReal_ne_zero.mpr (lt_trans (by norm_num) ht).ne')).continuousWithinAt
  have hnorm (t : ℝ) (ht : 1<t) : ‖(t : ℂ)‖=t := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (lt_trans (by norm_num) ht)]
  have hdiv (z : ℂ) (t : ℝ) (ht : 1<t) : ‖z/(t : ℂ)‖≤‖z‖ := by
    rw [norm_div,hnorm t ht]
    exact (div_le_iff₀ (lt_trans (by norm_num) ht)).mpr (by nlinarith [norm_nonneg z])
  have hc0 : ContinuousOn (endpointModel0 rho) (Ioi (1 : ℝ)) := by unfold endpointModel0;fun_prop
  have hc01 : ContinuousOn (endpointModel01 rho) (Ioi (1 : ℝ)) := by unfold endpointModel01;simp only [div_eq_mul_inv];fun_prop
  have hc1 : ContinuousOn (endpointModel1 rho) (Ioi (1 : ℝ)) := by unfold endpointModel1;fun_prop
  have hc11 : ContinuousOn (endpointModel11 rho) (Ioi (1 : ℝ)) := by unfold endpointModel11;fun_prop
  have hc12 : ContinuousOn (endpointModel12 rho) (Ioi (1 : ℝ)) := by unfold endpointModel12;simp only [div_eq_mul_inv];fun_prop
  refine ⟨?_,?_,?_,?_,?_⟩
  · apply (exponential_linear_tail_integrable 1).mono' (hc0.aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change 1<t at ht
    rw [endpointModel0_norm]
    nlinarith [Real.exp_pos (-t)]
  · apply (exponential_linear_tail_integrable (‖b‖+1)).mono' (hc01.aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [endpointModel01,norm_mul,norm_mul,imaginaryPower_norm,one_mul,Complex.norm_exp]
    simp only [Complex.neg_re,Complex.ofReal_re]
    have hb := (norm_sub_le (b/t) 1).trans (add_le_add (hdiv b t ht) (by simp : ‖(1 : ℂ)‖≤1))
    change ‖b/t-1‖*Real.exp (-t)≤_
    exact mul_le_mul_of_nonneg_right (hb.trans (by change ‖b‖+1≤‖b‖+1+t;change 1<t at ht;linarith)) (Real.exp_pos _).le
  · apply (exponential_linear_tail_integrable 0).mono' (hc1.aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simp [endpointModel1_norm,abs_of_pos (lt_trans (by norm_num : (0 : ℝ)<1) ht)]
  · apply (exponential_linear_tail_integrable ‖1+b‖).mono' (hc11.aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simp only [endpointModel11,norm_mul,imaginaryPower_norm,one_mul,Complex.norm_exp,Complex.neg_re,Complex.ofReal_re]
    exact mul_le_mul_of_nonneg_right (by simpa only [hnorm t ht] using norm_sub_le (1+b) (t : ℂ)) (Real.exp_pos _).le
  · apply (exponential_linear_tail_integrable (‖b*(1+b)‖+2*‖1+b‖)).mono' (hc12.aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simp only [endpointModel12,norm_mul,imaginaryPower_norm,one_mul,Complex.norm_exp,Complex.neg_re,Complex.ofReal_re]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    have hh := (norm_add_le (b*(1+b)/t-2*(1+b)) (t : ℂ)).trans
      (add_le_add (norm_sub_le _ _) (le_refl _))
    rw [hnorm t ht,norm_mul] at hh
    norm_num at hh
    have hbd := hdiv (b*(1+b)) t ht
    simp only [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs] at hbd
    exact hh.trans (by linarith)

end Inflation.Modulation

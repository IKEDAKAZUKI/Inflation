import Inflation.Modulation.EndpointWatson

/-! Oscillatory Gamma endpoint amplitudes with proved remainder limits.
The two signs of the real order are treated by the same branch calculation. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Modulation
open Set Filter Topology

theorem positive_real_mul_cpow (x : ℝ) (hx : 0<x) (z a : ℂ) (hz : z ≠ 0) :
    ((x : ℂ)*z)^a=(x : ℂ)^a*z^a := by
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne') hz),
    Complex.log_ofReal_mul hx hz,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
    Complex.cpow_def_of_ne_zero hz,← Complex.exp_add]
  congr 1
  rw [← Complex.ofReal_log hx.le]
  ring

def gammaLeading (rho : ℝ) (k : ℕ) (x : ℝ) : ℂ :=
  Complex.Gamma ((k+1 : ℂ)+Complex.I*rho)*imaginaryPower (-rho) x*
    Complex.I^(-((k+1 : ℂ)+Complex.I*rho))

theorem gammaModel_scaled_identity (rho : ℝ) (k : ℕ) (x : ℝ) (hx : 0<x) :
    (x : ℂ)^(k+1)*gammaModelTransform rho k x=
      Complex.Gamma ((k+1 : ℂ)+Complex.I*rho)*imaginaryPower (-rho) x*
        ((x : ℂ)⁻¹+Complex.I)^(-((k+1 : ℂ)+Complex.I*rho)) := by
  have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hz : (x : ℂ)⁻¹+Complex.I ≠ 0 := by
    intro he
    have hh := congrArg Complex.im he
    simp at hh
  have hc : (1+Complex.I*x : ℂ)=(x : ℂ)*((x : ℂ)⁻¹+Complex.I) := by
    rw [mul_add,mul_inv_cancel₀ hxc]
    ring
  unfold gammaModelTransform
  rw [hc,positive_real_mul_cpow x hx _ _ hz]
  have hpow : (x : ℂ)^(k+1)*(x : ℂ)^(-((k+1 : ℂ)+Complex.I*rho))=imaginaryPower (-rho) x := by
    rw [imaginaryPower_eq_cpow (-rho) x hx]
    have hh := Complex.cpow_add ((k+1 : ℕ) : ℂ) (-((k+1 : ℂ)+Complex.I*rho)) hxc
    simp only [Complex.cpow_natCast] at hh
    have hexp : ((k+1 : ℕ) : ℂ)+(-((k+1 : ℂ)+Complex.I*rho))=Complex.I*(-rho : ℝ) := by
      push_cast
      ring
    rw [hexp] at hh
    simpa only [Complex.ofReal_neg] using hh.symm
  calc
    _ = (Complex.Gamma ((k+1 : ℂ)+Complex.I*rho)*
      ((x : ℂ)^(k+1)*(x : ℂ)^(-((k+1 : ℂ)+Complex.I*rho))))*
      ((x : ℂ)⁻¹+Complex.I)^(-((k+1 : ℂ)+Complex.I*rho)) := by ring
    _ = _ := by rw [hpow]

/-- The exact Gamma model has a controlled leading oscillatory coefficient. -/
theorem gammaModel_asymptotic (rho : ℝ) (k : ℕ) :
    Tendsto (fun x : ℝ => (x : ℂ)^(k+1)*gammaModelTransform rho k x-gammaLeading rho k x)
      atTop (𝓝 (0 : ℂ)) := by
  let a : ℂ := (k+1)+Complex.I*rho
  have hi : Tendsto (fun x : ℝ => (x : ℂ)⁻¹) atTop (𝓝 (0 : ℂ)) := by
    have hh := (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp tendsto_inv_atTop_zero
    simpa only [Function.comp_def,Complex.ofReal_zero,Complex.ofReal_inv] using hh
  have hbase : Tendsto (fun x : ℝ => (x : ℂ)⁻¹+Complex.I) atTop (𝓝 Complex.I) := by
    simpa only [zero_add] using hi.add_const Complex.I
  have hcont : ContinuousAt (fun z : ℂ => z^(-a)) Complex.I :=
    continuousAt_cpow_const (by simp [Complex.mem_slitPlane_iff])
  have hpow := hcont.tendsto.comp hbase
  have hdiff : Tendsto (fun x : ℝ => ((x : ℂ)⁻¹+Complex.I)^(-a)-Complex.I^(-a)) atTop (𝓝 (0 : ℂ)) := by
    simpa only [Function.comp_def,sub_self] using hpow.sub_const (Complex.I^(-a))
  have hnorm : Tendsto (fun x : ℝ => ‖Complex.Gamma a‖*‖((x : ℂ)⁻¹+Complex.I)^(-a)-Complex.I^(-a)‖)
      atTop (𝓝 (0 : ℝ)) := by
    simpa only [norm_zero,mul_zero] using (tendsto_const_nhds (x := ‖Complex.Gamma a‖)).mul hdiff.norm
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply hnorm.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [gammaModel_scaled_identity rho k x hx]
  unfold gammaLeading
  change ‖Complex.Gamma a‖*‖((x : ℂ)⁻¹+Complex.I)^(-a)-Complex.I^(-a)‖=
    ‖Complex.Gamma a*imaginaryPower (-rho) x*((x : ℂ)⁻¹+Complex.I)^(-a)-
      Complex.Gamma a*imaginaryPower (-rho) x*Complex.I^(-a)‖
  rw [← mul_sub,norm_mul,norm_mul,imaginaryPower_norm,mul_one]

def endpointOscillation (rho x : ℝ) : ℂ :=
  Complex.Gamma (1+Complex.I*rho)*(Real.exp (Real.pi*rho/2) : ℂ)*imaginaryPower (-rho) x

theorem I_cpow_first_order (rho : ℝ) :
    Complex.I^(-(1+Complex.I*rho))= -Complex.I*(Real.exp (Real.pi*rho/2) : ℂ) := by
  rw [Complex.cpow_def_of_ne_zero Complex.I_ne_zero,Complex.log_I]
  have he : (Real.pi : ℂ)/2*Complex.I*(-(1+Complex.I*rho))=
      -(Real.pi : ℂ)/2*Complex.I+(Real.pi*rho/2 : ℝ) := by
    push_cast
    ring_nf
    simp only [Complex.I_sq]
    ring
  rw [he,Complex.exp_add,Complex.exp_neg_pi_div_two_mul_I,← Complex.ofReal_exp]

theorem gammaLeading_zero (rho x : ℝ) : gammaLeading rho 0 x= -Complex.I*endpointOscillation rho x := by
  simp only [gammaLeading,Nat.cast_zero,zero_add]
  rw [I_cpow_first_order]
  unfold endpointOscillation
  ring

theorem gammaLeading_one (rho x : ℝ) :
    gammaLeading rho 1 x= -(1+Complex.I*rho)*endpointOscillation rho x := by
  have ha : (1+Complex.I*rho : ℂ) ≠ 0 := by intro he;have hh := congrArg Complex.re he;norm_num at hh
  have hG : Complex.Gamma (2+Complex.I*rho)=(1+Complex.I*rho)*Complex.Gamma (1+Complex.I*rho) := by
    convert! Complex.Gamma_add_one (1+Complex.I*rho) ha using 1
    congr 1
    ring
  have hpow : Complex.I^(-(2+Complex.I*rho))= -Complex.I*Complex.I^(-(1+Complex.I*rho)) := by
    have he : -(2+Complex.I*rho : ℂ)=(-1)+(-(1+Complex.I*rho)) := by ring
    rw [he,Complex.cpow_add _ _ Complex.I_ne_zero]
    rw [show Complex.I^(-1 : ℂ)= -Complex.I by rw [Complex.cpow_neg_one];exact Complex.inv_I]
  simp only [gammaLeading,Nat.cast_one,one_add_one_eq_two]
  rw [hG,hpow,I_cpow_first_order]
  unfold endpointOscillation
  have hI3 : Complex.I ^ 3 = -Complex.I := by
    calc
      _ = Complex.I ^ 2 * Complex.I := by ring
      _ = -Complex.I := by rw [Complex.I_sq]; ring
  ring_nf
  simp only [Complex.I_sq, hI3]
  ring

end Inflation.Modulation

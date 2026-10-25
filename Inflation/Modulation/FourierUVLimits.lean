import Inflation.Modulation.AsymptoticCalculus
import Inflation.Modulation.FourierSymmetry

/-! Ultraviolet limits of the actual Fourier combinations entering the
physical adjoint. The regular-end derivative term is retained until its
imaginary part vanishes. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Modulation
open Filter Topology Set ComplexConjugate

theorem pairedGammaLeading_bounded (r M : ℝ) (k : ℕ) :
    ∃ C : ℝ, ∀ x, ‖pairedGammaLeading r M k x‖≤C := by
  let p := fun rho : ℝ => ‖Complex.Gamma ((k+1 : ℂ)+Complex.I*rho)‖*
    ‖Complex.I^(-((k+1 : ℂ)+Complex.I*rho))‖
  have hp (rho x : ℝ) : ‖gammaLeading rho k x‖=p rho := by
    simp [gammaLeading,p,imaginaryPower_norm]
  refine ⟨‖legendreEndpointCoefficient r M‖*p (r/2)+
    ‖conj (legendreEndpointCoefficient r M)‖*p (-r/2),?_⟩
  intro x
  exact (norm_add_le _ _).trans (by simp only [norm_mul,hp];exact le_rfl)

theorem positiveFourierHalf_low_asymptotic (r M : ℝ) (n : ℕ) (hn : n≤2) :
    Tendsto (fun x : ℝ => (x : ℂ)*positiveFourierHalf r M n x-
      Complex.I^n*unitPhase x*pairedGammaLeading r M 0 x) atTop (𝓝 0) := by
  let p := endpointMonomialData n
  have hp : p.value 0=1 := by
    dsimp only [p]
    interval_cases n <;> norm_num [endpointMonomialData,EndpointSmooth.polynomial]
  have he : (fun z : ℝ => (1-(z : ℂ))^n*(normalizedLegendreCurve r M).value (1-z))=
      pairedEndpoint0 r M p := by
    funext z
    rw [pairedEndpoint0_value]
    congr 1
    dsimp only [p]
    interval_cases n <;> dsimp [endpointMonomialData,EndpointSmooth.polynomial] <;> ring
  have h := paired_watson_order_one r M p
  rw [hp] at h
  simp only [one_mul] at h
  have hh := bounded_mul_zero atTop _ (fun x => Complex.I^n*unitPhase x) 1 h
    (fun x => by simp [norm_pow])
  convert! hh using 1
  funext x
  rw [positiveFourierHalf_substitution,he]
  dsimp [unitPhase]
  ring

theorem positiveFourierHalf_low_zero (r M : ℝ) (n : ℕ) (hn : n≤2) :
    Tendsto (positiveFourierHalf r M n) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := pairedGammaLeading_bounded r M 0
  have hb (x : ℝ) : ‖Complex.I^n*unitPhase x*pairedGammaLeading r M 0 x‖≤C := by
    simpa only [norm_mul,norm_pow,Complex.norm_I,one_pow,unitPhase_norm,one_mul] using hC x
  have h := approx_div_complex_zero _ _ C (positiveFourierHalf_low_asymptotic r M n hn) hb
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  field_simp

theorem physicalFourierJet_uv_zero (r m : ℝ) (hr : r ≠ 0) (n : ℕ) (hn : n≤2) :
    Tendsto (physicalFourierJet r m n) atTop (𝓝 0) := by
  have h := (Complex.continuous_im.tendsto (0 : ℂ)).comp
    (positiveFourierHalf_low_zero r (physicalMassSq r m) n hn)
  rw [funext (physicalFourierJet_half r m hr n)]
  simpa only [Function.comp_def,Complex.zero_im,mul_zero] using! h.const_mul 2

theorem physicalFourierJet_scaled_asymptotic (r m : ℝ) (hr : r ≠ 0) (n : ℕ) (hn : n≤2) :
    Tendsto (fun x => x*physicalFourierJet r m n x-
      2*(Complex.I^n*unitPhase x*pairedGammaLeading r (physicalMassSq r m) 0 x).im)
      atTop (𝓝 (0 : ℝ)) := by
  have h := (Complex.continuous_im.tendsto (0 : ℂ)).comp
    (positiveFourierHalf_low_asymptotic r (physicalMassSq r m) n hn)
  have hh := h.const_mul 2
  convert! hh using 1
  · funext x
    rw [physicalFourierJet_half r m hr]
    simp only [Function.comp_def,Complex.sub_im,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,add_zero]
    ring
  · simp

 @[simp] theorem unitPhase_oscKernel_one (x : ℝ) : unitPhase x*oscKernel x 1=1 := by
  unfold unitPhase oscKernel
  rw [← Complex.exp_add]
  have he : Complex.I*(x : ℂ)+(-Complex.I*(x : ℂ)*(1 : ℝ))=0 := by push_cast;ring
  rw [he,Complex.exp_zero]

theorem positiveFourierHalf_weighted_asymptotics (r M : ℝ) (hr : r ≠ 0) :
    Tendsto (fun x : ℝ => (x : ℂ)^2*(positiveFourierHalf r M 0 x+positiveFourierHalf r M 2 x)-
      2*(unitPhase x*pairedGammaLeading r M 1 x)+1) atTop (𝓝 0) ∧
    Tendsto (fun x : ℝ => (x : ℂ)^2*(positiveFourierHalf r M 1 x+positiveFourierHalf r M 3 x)-
      2*(Complex.I*unitPhase x*pairedGammaLeading r M 1 x)) atTop (𝓝 0) := by
  constructor
  · have h := unitPhase_mul_zero _ (paired_watson_order_two r M hr (EndpointSmooth.polynomial 2 (-1) 0))
    convert! h using 1
    funext x
    rw [(fourierHalf_linear_combination r M hr x).1]
    dsimp [EndpointSmooth.polynomial]
    have he := unitPhase_oscKernel_one x
    dsimp [unitPhase] at *
    linear_combination -he
  · have hw := paired_watson_order_two r M hr (EndpointSmooth.polynomial 2 (-3) 1)
    have h := bounded_mul_zero atTop _ (fun x => Complex.I*unitPhase x) 1 hw
      (fun x => by simp)
    convert! h using 1
    funext x
    rw [(fourierHalf_linear_combination r M hr x).2]
    dsimp [EndpointSmooth.polynomial,unitPhase]
    ring

theorem physicalFourierJet_weighted_asymptotics (r m : ℝ) (hr : r ≠ 0) :
    Tendsto (fun x => x^2*(physicalFourierJet r m 0 x+physicalFourierJet r m 2 x)-
      4*(unitPhase x*pairedGammaLeading r (physicalMassSq r m) 1 x).im) atTop (𝓝 (0 : ℝ)) ∧
    Tendsto (fun x => x^2*(physicalFourierJet r m 1 x+physicalFourierJet r m 3 x)-
      4*(Complex.I*unitPhase x*pairedGammaLeading r (physicalMassSq r m) 1 x).im) atTop (𝓝 (0 : ℝ)) := by
  obtain ⟨h0,h1⟩ := positiveFourierHalf_weighted_asymptotics r (physicalMassSq r m) hr
  constructor
  · have h := ((Complex.continuous_im.tendsto (0 : ℂ)).comp h0).const_mul 2
    convert! h using 1
    · funext x
      simp [physicalFourierJet_half r m hr,Complex.mul_im,Complex.add_im,Complex.sub_im,
        pow_two,Complex.mul_re]
      ring
    · simp
  · have h := ((Complex.continuous_im.tendsto (0 : ℂ)).comp h1).const_mul 2
    convert! h using 1
    · funext x
      simp [physicalFourierJet_half r m hr,Complex.mul_im,Complex.add_im,Complex.sub_im,
        pow_two,Complex.mul_re]
      ring
    · simp

end Inflation.Modulation

import Inflation.Modulation.EndpointSmooth
import Inflation.Modulation.OscillatoryCalculus

/-! Derivative-controlled endpoint remainders. Subtracting the actual
exponential model yields integrable first and second derivatives, uniformly
up to the endpoint for each fixed oscillatory exponent. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Modulation
open MeasureTheory Set Filter Topology

def imaginaryPower (rho z : ℝ) : ℂ := Complex.exp (Complex.I*rho*(Real.log z:ℂ))

@[simp] theorem imaginaryPower_norm (rho z : ℝ) : ‖imaginaryPower rho z‖=1 := by
  rw [imaginaryPower,Complex.norm_exp]
  simp

theorem imaginaryPower_hasDerivAt (rho z : ℝ) (hz : 0<z) :
    HasDerivAt (imaginaryPower rho) (imaginaryPower rho z*(Complex.I*rho/z)) z := by
  have h := (((Real.hasDerivAt_log hz.ne').ofReal_comp).const_mul (Complex.I*rho)).cexp
  convert! h using 1
  dsimp [imaginaryPower]
  push_cast
  ring

def endpointRemainder0 (rho : ℝ) (u : EndpointSmooth) (z : ℝ) : ℂ :=
  imaginaryPower rho z*u.remainder.value z

def endpointRemainder01 (rho : ℝ) (u : EndpointSmooth) (z : ℝ) : ℂ :=
  imaginaryPower rho z*(u.remainder.first z+Complex.I*rho/z*u.remainder.value z)

def endpointRemainder1 (rho : ℝ) (u : EndpointSmooth) (z : ℝ) : ℂ :=
  (z:ℂ)*imaginaryPower rho z*u.remainder.value z

def endpointRemainder11 (rho : ℝ) (u : EndpointSmooth) (z : ℝ) : ℂ :=
  imaginaryPower rho z*((1+Complex.I*rho)*u.remainder.value z+(z:ℂ)*u.remainder.first z)

def endpointRemainder12 (rho : ℝ) (u : EndpointSmooth) (z : ℝ) : ℂ :=
  imaginaryPower rho z*(Complex.I*rho*(1+Complex.I*rho)/z*u.remainder.value z+
    2*(1+Complex.I*rho)*u.remainder.first z+(z:ℂ)*u.remainder.second z)

theorem endpointRemainder0_derivative (rho : ℝ) (u : EndpointSmooth) {z : ℝ} (hz : z ∈ Ioc 0 1) :
    HasDerivAt (endpointRemainder0 rho u) (endpointRemainder01 rho u z) z := by
  convert! (imaginaryPower_hasDerivAt rho z hz.1).mul (u.remainder.derivative z ⟨hz.1.le,hz.2⟩) using 1
  dsimp [endpointRemainder01]
  ring

theorem endpointRemainder1_derivative (rho : ℝ) (u : EndpointSmooth) {z : ℝ} (hz : z ∈ Ioc 0 1) :
    HasDerivAt (endpointRemainder1 rho u) (endpointRemainder11 rho u z) z := by
  have h := ((hasDerivAt_id z).ofReal_comp.mul (imaginaryPower_hasDerivAt rho z hz.1)).mul
    (u.remainder.derivative z ⟨hz.1.le,hz.2⟩)
  convert! h using 1
  dsimp [endpointRemainder11]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hz.1.ne']
  <;> ring

theorem endpointRemainder11_derivative (rho : ℝ) (u : EndpointSmooth) {z : ℝ} (hz : z ∈ Ioc 0 1) :
    HasDerivAt (endpointRemainder11 rho u) (endpointRemainder12 rho u z) z := by
  have h := (imaginaryPower_hasDerivAt rho z hz.1).mul
    (((u.remainder.derivative z ⟨hz.1.le,hz.2⟩).const_mul (1+Complex.I*rho)).add
      ((hasDerivAt_id z).ofReal_comp.mul (u.remainder.derivative_first z ⟨hz.1.le,hz.2⟩)))
  convert! h using 1
  dsimp [endpointRemainder12]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hz.1.ne']
  <;> ring

/-- Cancellation by the actual Taylor remainder removes the inverse endpoint power. -/
theorem endpoint_remainder_bounds (rho : ℝ) (u : EndpointSmooth) :
    ∃ K : ℝ,0<K ∧ ∀ z ∈ Ioc (0:ℝ) 1,
      ‖endpointRemainder0 rho u z‖≤K*z ∧ ‖endpointRemainder01 rho u z‖≤K ∧
      ‖endpointRemainder1 rho u z‖≤K*z ∧ ‖endpointRemainder11 rho u z‖≤K*z ∧
      ‖endpointRemainder12 rho u z‖≤K := by
  obtain ⟨C,hC,hb⟩ := u.remainder_bounds
  let b : ℂ := Complex.I*rho
  let K := max (max C (C*(1+‖b‖)))
    (max (C*(1+‖1+b‖)) (C*(‖b‖*‖1+b‖+2*‖1+b‖+1)))+1
  have hn : 0≤‖b‖ := norm_nonneg _
  have hnb : 0≤‖1+b‖ := norm_nonneg _
  have hKC : C≤K := (le_max_left _ _).trans ((le_max_left _ _).trans (by dsimp [K];linarith))
  have hK1 : C*(1+‖b‖)≤K := (le_max_right _ _).trans ((le_max_left _ _).trans (by dsimp [K];linarith))
  have hK2 : C*(1+‖1+b‖)≤K := (le_max_left _ _).trans ((le_max_right _ _).trans (by dsimp [K];linarith))
  have hK3 : C*(‖b‖*‖1+b‖+2*‖1+b‖+1)≤K :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (by dsimp [K];linarith))
  refine ⟨K,hC.trans_le hKC,?_⟩
  intro z hz
  obtain ⟨h0,h1,h2⟩ := hb z ⟨hz.1.le,hz.2⟩
  have hdiv : ‖u.remainder.value z‖/z≤C := (div_le_iff₀ hz.1).mpr (by simpa [mul_comm] using h0)
  have hpow : ‖(z:ℂ)‖=z := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hz.1]
  have hratio : ‖(b/(z:ℂ))*u.remainder.value z‖≤‖b‖*C := by
    rw [norm_mul,norm_div,hpow]
    have h := mul_le_mul_of_nonneg_left hdiv hn
    simpa only [div_mul_eq_mul_div,mul_div_assoc] using h
  have hratio2 : ‖(b*(1+b)/(z:ℂ))*u.remainder.value z‖≤‖b‖*‖1+b‖*C := by
    rw [norm_mul,norm_div,norm_mul,hpow]
    have h := mul_le_mul_of_nonneg_left hdiv (mul_nonneg hn hnb)
    convert! h using 1 <;> ring
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [endpointRemainder0,norm_mul,imaginaryPower_norm,one_mul]
    exact h0.trans (mul_le_mul_of_nonneg_right hKC hz.1.le)
  · rw [endpointRemainder01,norm_mul,imaginaryPower_norm,one_mul]
    exact (norm_add_le _ _).trans (by change ‖u.remainder.first z‖+‖b/z*u.remainder.value z‖≤K;nlinarith)
  · rw [endpointRemainder1,norm_mul,norm_mul,imaginaryPower_norm,mul_one,hpow]
    have hsmall : ‖u.remainder.value z‖≤C := h0.trans (by nlinarith [hz.2])
    exact (mul_le_mul_of_nonneg_left hsmall hz.1.le).trans
      (by nlinarith [mul_le_mul_of_nonneg_right hKC hz.1.le])
  · rw [endpointRemainder11,norm_mul,imaginaryPower_norm,one_mul]
    have h := norm_add_le ((1+b)*u.remainder.value z) ((z:ℂ)*u.remainder.first z)
    simp only [norm_mul,hpow] at h
    have hfirst := mul_le_mul_of_nonneg_left h0 hnb
    have hsecond := mul_le_mul_of_nonneg_left h1 hz.1.le
    change ‖(1+b)*u.remainder.value z+(z:ℂ)*u.remainder.first z‖≤K*z
    have hk := mul_le_mul_of_nonneg_right hK2 hz.1.le
    nlinarith
  · rw [endpointRemainder12,norm_mul,imaginaryPower_norm,one_mul]
    have h := (norm_add_le (b*(1+b)/z*u.remainder.value z+2*(1+b)*u.remainder.first z)
      ((z:ℂ)*u.remainder.second z)).trans (add_le_add (norm_add_le _ _) (le_refl _))
    have hfirst : ‖2*(1+b)*u.remainder.first z‖≤2*‖1+b‖*C := by
      rw [norm_mul,norm_mul];norm_num;gcongr
    have hsecond : ‖(z:ℂ)*u.remainder.second z‖≤C := by
      rw [norm_mul,hpow];exact (mul_le_mul hz.2 h2 (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)
    change ‖b*(1+b)/z*u.remainder.value z+2*(1+b)*u.remainder.first z+(z:ℂ)*u.remainder.second z‖≤K
    linarith

end Inflation.Modulation

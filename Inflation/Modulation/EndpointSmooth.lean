import Inflation.Modulation.EndpointFunctions
import Mathlib.Analysis.Calculus.MeanValue

/-! Smooth coefficients on the compact endpoint interval and quantitative
Taylor cancellation. The coefficient hypotheses are later discharged by the
explicit analytic endpoint functions. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Modulation
open Set Filter Topology

structure EndpointSmooth where
  value : ℝ → ℂ
  first : ℝ → ℂ
  second : ℝ → ℂ
  derivative : ∀ z ∈ Icc (0 : ℝ) 1,HasDerivAt value (first z) z
  derivative_first : ∀ z ∈ Icc (0 : ℝ) 1,HasDerivAt first (second z) z
  second_continuous : ContinuousOn second (Icc (0 : ℝ) 1)

theorem EndpointSmooth.value_continuous (u : EndpointSmooth) : ContinuousOn u.value (Icc (0 : ℝ) 1) :=
  fun z hz => (u.derivative z hz).continuousAt.continuousWithinAt

theorem EndpointSmooth.first_continuous (u : EndpointSmooth) : ContinuousOn u.first (Icc (0 : ℝ) 1) :=
  fun z hz => (u.derivative_first z hz).continuousAt.continuousWithinAt

def EndpointSmooth.scale (u : EndpointSmooth) (c : ℂ) : EndpointSmooth where
  value z := c*u.value z
  first z := c*u.first z
  second z := c*u.second z
  derivative z hz := (u.derivative z hz).const_mul c
  derivative_first z hz := (u.derivative_first z hz).const_mul c
  second_continuous := continuousOn_const.mul u.second_continuous

def EndpointSmooth.mul (u v : EndpointSmooth) : EndpointSmooth where
  value z := u.value z*v.value z
  first z := u.first z*v.value z+u.value z*v.first z
  second z := u.second z*v.value z+2*u.first z*v.first z+u.value z*v.second z
  derivative z hz := (u.derivative z hz).mul (v.derivative z hz)
  derivative_first z hz := by
    have h := ((u.derivative_first z hz).mul (v.derivative z hz)).add
      ((u.derivative z hz).mul (v.derivative_first z hz))
    convert! h using 1
    ring
  second_continuous := by
    have h0 := u.value_continuous;have h1 := u.first_continuous
    have h2 := v.value_continuous;have h3 := v.first_continuous
    exact ((u.second_continuous.mul h2).add ((continuousOn_const.mul h1).mul h3)).add
      (h0.mul v.second_continuous)

def EndpointSmooth.polynomial (a b c : ℂ) : EndpointSmooth where
  value z := a+b*z+c*(z : ℂ)^2
  first z := b+2*c*z
  second _ := 2*c
  derivative z _ := by
    have hz := (hasDerivAt_id z).ofReal_comp
    convert! ((hasDerivAt_const z a).add (hz.const_mul b)).add ((hz.pow 2).const_mul c) using 1 ;
      simp only [Complex.ofReal_one,zero_add,mul_one,Nat.cast_ofNat,id_eq] ; ring
  derivative_first z _ := by
    have hz := (hasDerivAt_id z).ofReal_comp
    convert! (hasDerivAt_const z b).add (hz.const_mul (2*c)) using 1 ; simp
  second_continuous := continuousOn_const

def EndpointSmooth.exponential : EndpointSmooth where
  value z := Complex.exp (-(z : ℂ))
  first z := -Complex.exp (-(z : ℂ))
  second z := Complex.exp (-(z : ℂ))
  derivative z _ := by
    have h := ((hasDerivAt_id z).ofReal_comp.neg).cexp
    simpa using! h
  derivative_first z _ := by
    have h := (((hasDerivAt_id z).ofReal_comp.neg).cexp).neg
    simpa using! h
  second_continuous := by fun_prop

def EndpointSmooth.remainder (u : EndpointSmooth) : EndpointSmooth where
  value z := u.value z-u.value 0*Complex.exp (-(z : ℂ))
  first z := u.first z+u.value 0*Complex.exp (-(z : ℂ))
  second z := u.second z-u.value 0*Complex.exp (-(z : ℂ))
  derivative z hz := by
    have h := (u.derivative z hz).sub
      ((EndpointSmooth.exponential.derivative z hz).const_mul (u.value 0))
    simpa only [EndpointSmooth.exponential,mul_neg,sub_neg_eq_add] using! h
  derivative_first z hz := by
    have h := (u.derivative_first z hz).add
      ((EndpointSmooth.exponential.derivative z hz).const_mul (u.value 0))
    simpa only [EndpointSmooth.exponential,mul_neg,← sub_eq_add_neg] using! h
  second_continuous := u.second_continuous.sub (by fun_prop)

@[simp] theorem EndpointSmooth.remainder_zero (u : EndpointSmooth) : u.remainder.value 0=0 := by
  simp [EndpointSmooth.remainder]

theorem continuous_endpoint_bound (f : ℝ → ℂ) (hf : ContinuousOn f (Icc (0 : ℝ) 1)) :
    ∃ K : ℝ,0<K ∧ ∀ z ∈ Icc (0 : ℝ) 1,‖f z‖≤K := by
  obtain ⟨v,hv,hmax⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).exists_isMaxOn
    ⟨0,by norm_num⟩ hf.norm
  refine ⟨‖f v‖+1,by positivity,?_⟩
  intro z hz
  have h := hmax hz
  change ‖f z‖≤‖f v‖ at h
  linarith

/-- Taylor cancellation supplies the factor z in the true remainder, and
uniform bounds for both actual derivatives. -/
theorem EndpointSmooth.remainder_bounds (u : EndpointSmooth) :
    ∃ K : ℝ,0<K ∧ ∀ z ∈ Icc (0 : ℝ) 1,
      ‖u.remainder.value z‖≤K*z ∧ ‖u.remainder.first z‖≤K ∧ ‖u.remainder.second z‖≤K := by
  obtain ⟨K1,hK1,h1⟩ := continuous_endpoint_bound _ u.remainder.first_continuous
  obtain ⟨K2,hK2,h2⟩ := continuous_endpoint_bound _ u.remainder.second_continuous
  let K := K1+K2
  have hb (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) : ‖u.remainder.first z‖≤K :=
    (h1 z hz).trans (by dsimp [K];linarith)
  refine ⟨K,add_pos hK1 hK2,?_⟩
  intro z hz
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t ht => (u.remainder.derivative t ht).hasDerivWithinAt) (fun t ht => hb t ⟨ht.1,ht.2.le⟩) z hz
  rw [u.remainder_zero,sub_zero,sub_zero] at h
  exact ⟨h,hb z hz,(h2 z hz).trans (by dsimp [K];linarith)⟩

end Inflation.Modulation

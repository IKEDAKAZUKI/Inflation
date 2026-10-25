import Inflation.Modulation.RemainderIntegrals
import Inflation.Modulation.ExponentialTransforms

/-! Endpoint asymptotics with the derivative remainder required by the physical
adjoint. The exponentially damped Gamma model is subtracted before integration
by parts, and each remainder is an actual L1 Fourier transform. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Modulation
open MeasureTheory Set Filter Topology

def endpointProfile0 (rho : ℝ) (u : EndpointSmooth) (t : ℝ) : ℂ :=
  imaginaryPower rho t*u.value t

def endpointProfile1 (rho : ℝ) (u : EndpointSmooth) (t : ℝ) : ℂ :=
  (t : ℂ)*imaginaryPower rho t*u.value t

def endpointProfile11 (rho : ℝ) (u : EndpointSmooth) (t : ℝ) : ℂ :=
  imaginaryPower rho t*((1+Complex.I*rho)*u.value t+(t : ℂ)*u.first t)

theorem profile0_decomposition (rho : ℝ) (u : EndpointSmooth) (t : ℝ) :
    endpointProfile0 rho u t=endpointRemainder0 rho u t+u.value 0*endpointModel0 rho t := by
  dsimp [endpointProfile0,endpointRemainder0,EndpointSmooth.remainder,endpointModel0]
  ring

theorem profile1_decomposition (rho : ℝ) (u : EndpointSmooth) (t : ℝ) :
    endpointProfile1 rho u t=endpointRemainder1 rho u t+u.value 0*endpointModel1 rho t := by
  dsimp [endpointProfile1,endpointRemainder1,EndpointSmooth.remainder,endpointModel1,endpointModel0]
  ring

theorem profile11_decomposition (rho : ℝ) (u : EndpointSmooth) (t : ℝ) :
    endpointProfile11 rho u t=endpointRemainder11 rho u t+u.value 0*endpointModel11 rho t := by
  dsimp [endpointProfile11,endpointRemainder11,EndpointSmooth.remainder,endpointModel11]
  ring

theorem endpointProfiles_integrable (rho : ℝ) (u : EndpointSmooth) :
    IntegrableOn (endpointProfile0 rho u) (Icc (0 : ℝ) 1) ∧
    IntegrableOn (endpointProfile1 rho u) (Icc (0 : ℝ) 1) := by
  have hq := endpointRemainders_integrable rho u
  have hm := endpointModels_integrable_positive rho
  constructor
  · apply (hq.1.add ((positive_integrable_unit _ hm.1).const_mul (u.value 0))).congr
    filter_upwards with t
    exact (profile0_decomposition rho u t).symm
  · apply (hq.2.2.1.add ((positive_integrable_unit _ hm.2).const_mul (u.value 0))).congr
    filter_upwards with t
    exact (profile1_decomposition rho u t).symm

theorem endpointModel11_tends_zero (rho : ℝ) :
    Tendsto (endpointModel11 rho) atTop (𝓝 (0 : ℂ)) := by
  have h := ((tendsto_const_nhds (x := (1+Complex.I*rho : ℂ))).mul (endpointModel0_tends_zero rho)).sub (endpointModel1_tends_zero rho)
  have he : endpointModel11 rho=(fun t => (1+Complex.I*rho)*endpointModel0 rho t-endpointModel1 rho t) := by
    funext t
    dsimp [endpointModel11,endpointModel0,endpointModel1]
    ring
  rw [he]
  simpa only [mul_zero,sub_zero] using h

theorem endpointIntegral0_difference (rho : ℝ) (u : EndpointSmooth) (x : ℝ) :
    oscIntegral (Icc (0 : ℝ) 1) (endpointProfile0 rho u) x-u.value 0*gammaModelTransform rho 0 x=
      oscIntegral (Icc (0 : ℝ) 1) (endpointRemainder0 rho u) x-
      u.value 0*oscIntegral (Ioi (1 : ℝ)) (endpointModel0 rho) x := by
  have hq := (endpointRemainders_integrable rho u).1
  have hm := (endpointModels_integrable_positive rho).1
  have hfun := funext (profile0_decomposition rho u)
  rw [hfun,oscIntegral_add _ _ _ hq ((positive_integrable_unit _ hm).const_mul _),oscIntegral_const_mul]
  have h := oscIntegral_positive_split (endpointModel0 rho) hm x
  rw [endpointModel0_transform] at h
  linear_combination (u.value 0)*h

theorem endpointIntegral1_difference (rho : ℝ) (u : EndpointSmooth) (x : ℝ) :
    oscIntegral (Icc (0 : ℝ) 1) (endpointProfile1 rho u) x-u.value 0*gammaModelTransform rho 1 x=
      oscIntegral (Icc (0 : ℝ) 1) (endpointRemainder1 rho u) x-
      u.value 0*oscIntegral (Ioi (1 : ℝ)) (endpointModel1 rho) x := by
  have hq := (endpointRemainders_integrable rho u).2.2.1
  have hm := (endpointModels_integrable_positive rho).2
  have hfun := funext (profile1_decomposition rho u)
  rw [hfun,oscIntegral_add _ _ _ hq ((positive_integrable_unit _ hm).const_mul _),oscIntegral_const_mul]
  have h := oscIntegral_positive_split (endpointModel1 rho) hm x
  rw [endpointModel1_transform] at h
  linear_combination (u.value 0)*h

lemma first_parts_algebra (x : ℝ) (D E b : ℂ)
    (h : (-Complex.I*x)*D=b-E) : (x : ℂ)*D-Complex.I*b= -Complex.I*E := by
  have hh := congrArg (fun z : ℂ => Complex.I*z) h
  ring_nf at hh
  simp only [Complex.I_sq] at hh
  linear_combination hh

lemma second_parts_algebra (x : ℝ) (D E1 E2 b b1 : ℂ)
    (h : (-Complex.I*x)*D=b-E1) (h1 : (-Complex.I*x)*E1=b1-E2) :
    (x : ℂ)^2*D-Complex.I*x*b-b1= -E2 := by
  have hh := congrArg (fun z : ℂ => (-Complex.I*x)*z) h
  rw [mul_sub,h1] at hh
  ring_nf at hh
  simp only [Complex.I_sq] at hh
  linear_combination -hh

/-- Leading endpoint model with a rigorous o(1/x) remainder and the exact
regular-end boundary term. -/
theorem endpoint_watson_order_one (rho : ℝ) (u : EndpointSmooth) :
    Tendsto (fun x : ℝ => (x : ℂ)*(oscIntegral (Icc (0 : ℝ) 1) (endpointProfile0 rho u) x-
      u.value 0*gammaModelTransform rho 0 x)-Complex.I*endpointProfile0 rho u 1*oscKernel x 1)
      atTop (𝓝 (0 : ℂ)) := by
  have hq := endpointRemainders_integrable rho u
  have hl := (endpointRemainders_zero_limits rho u).1
  have hm := endpointModels_integrable_tail rho
  let E := fun x => oscIntegral (Icc (0 : ℝ) 1) (endpointRemainder01 rho u) x-
    u.value 0*oscIntegral (Ioi (1 : ℝ)) (endpointModel01 rho) x
  have hE : Tendsto E atTop (𝓝 (0 : ℂ)) := by
    have h := (oscIntegral_tends_zero (Icc (0 : ℝ) 1) measurableSet_Icc (endpointRemainder01 rho u)).sub
      ((tendsto_const_nhds (x := u.value 0)).mul (oscIntegral_tends_zero (Ioi (1 : ℝ)) measurableSet_Ioi (endpointModel01 rho)))
    simpa only [E,mul_zero,sub_zero] using h
  have he (x : ℝ) : (x : ℂ)*(oscIntegral (Icc (0 : ℝ) 1) (endpointProfile0 rho u) x-
      u.value 0*gammaModelTransform rho 0 x)-Complex.I*endpointProfile0 rho u 1*oscKernel x 1=
      -Complex.I*E x := by
    have hp := oscIntegral_finite_parts _ _ 0 1 (by norm_num) hq.1 hq.2.1
      (fun t ht => endpointRemainder0_derivative rho u ⟨ht.1,ht.2.le⟩) 0
      (endpointRemainder0 rho u 1) hl
      ((endpointRemainder0_derivative rho u (z := 1) (by norm_num)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) x
    have ht := oscIntegral_tail_parts _ _ 1
      (endpointModel0_hasDerivAt rho 1 (by norm_num)).continuousAt.continuousWithinAt hm.1 hm.2.1
      (fun t ht => endpointModel0_hasDerivAt rho t (lt_trans (by norm_num) ht))
      (endpointModel0_tends_zero rho) x
    have hd : (-Complex.I*x)*(oscIntegral (Icc (0 : ℝ) 1) (endpointProfile0 rho u) x-
        u.value 0*gammaModelTransform rho 0 x)=endpointProfile0 rho u 1*oscKernel x 1-E x := by
      rw [endpointIntegral0_difference,profile0_decomposition]
      dsimp [E]
      linear_combination hp-(u.value 0)*ht
    simpa only [mul_assoc] using first_parts_algebra x _ _ _ hd
  have h := (tendsto_const_nhds (x := (-Complex.I : ℂ))).mul hE
  simpa only [← he,mul_zero] using h

/-- The weighted endpoint model has the required second-order remainder.
Every derivative and both integration-by-parts steps refer to the same u. -/
theorem endpoint_watson_order_two (rho : ℝ) (u : EndpointSmooth) :
    Tendsto (fun x : ℝ => (x : ℂ)^2*(oscIntegral (Icc (0 : ℝ) 1) (endpointProfile1 rho u) x-
      u.value 0*gammaModelTransform rho 1 x)-Complex.I*x*endpointProfile1 rho u 1*oscKernel x 1-
      endpointProfile11 rho u 1*oscKernel x 1) atTop (𝓝 (0 : ℂ)) := by
  have hq := endpointRemainders_integrable rho u
  have hl := endpointRemainders_zero_limits rho u
  have hm := endpointModels_integrable_tail rho
  let E1 := fun x => oscIntegral (Icc (0 : ℝ) 1) (endpointRemainder11 rho u) x-
    u.value 0*oscIntegral (Ioi (1 : ℝ)) (endpointModel11 rho) x
  let E2 := fun x => oscIntegral (Icc (0 : ℝ) 1) (endpointRemainder12 rho u) x-
    u.value 0*oscIntegral (Ioi (1 : ℝ)) (endpointModel12 rho) x
  have hE : Tendsto E2 atTop (𝓝 (0 : ℂ)) := by
    have h := (oscIntegral_tends_zero (Icc (0 : ℝ) 1) measurableSet_Icc (endpointRemainder12 rho u)).sub
      ((tendsto_const_nhds (x := u.value 0)).mul (oscIntegral_tends_zero (Ioi (1 : ℝ)) measurableSet_Ioi (endpointModel12 rho)))
    simpa only [E2,mul_zero,sub_zero] using h
  have he (x : ℝ) : (x : ℂ)^2*(oscIntegral (Icc (0 : ℝ) 1) (endpointProfile1 rho u) x-
      u.value 0*gammaModelTransform rho 1 x)-Complex.I*x*endpointProfile1 rho u 1*oscKernel x 1-
      endpointProfile11 rho u 1*oscKernel x 1= -E2 x := by
    have hq1 := oscIntegral_finite_parts _ _ 0 1 (by norm_num) hq.2.2.1 hq.2.2.2.1
      (fun t ht => endpointRemainder1_derivative rho u ⟨ht.1,ht.2.le⟩) 0
      (endpointRemainder1 rho u 1) hl.2.1
      ((endpointRemainder1_derivative rho u (z := 1) (by norm_num)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) x
    have hq2 := oscIntegral_finite_parts _ _ 0 1 (by norm_num) hq.2.2.2.1 hq.2.2.2.2
      (fun t ht => endpointRemainder11_derivative rho u ⟨ht.1,ht.2.le⟩) 0
      (endpointRemainder11 rho u 1) hl.2.2
      ((endpointRemainder11_derivative rho u (z := 1) (by norm_num)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) x
    have ht1 := oscIntegral_tail_parts _ _ 1
      (endpointModel1_hasDerivAt rho 1 (by norm_num)).continuousAt.continuousWithinAt hm.2.2.1 hm.2.2.2.1
      (fun t ht => endpointModel1_hasDerivAt rho t (lt_trans (by norm_num) ht))
      (endpointModel1_tends_zero rho) x
    have ht2 := oscIntegral_tail_parts _ _ 1
      (endpointModel11_hasDerivAt rho 1 (by norm_num)).continuousAt.continuousWithinAt hm.2.2.2.1 hm.2.2.2.2
      (fun t ht => endpointModel11_hasDerivAt rho t (lt_trans (by norm_num) ht))
      (endpointModel11_tends_zero rho) x
    have hd1 : (-Complex.I*x)*(oscIntegral (Icc (0 : ℝ) 1) (endpointProfile1 rho u) x-
        u.value 0*gammaModelTransform rho 1 x)=endpointProfile1 rho u 1*oscKernel x 1-E1 x := by
      rw [endpointIntegral1_difference,profile1_decomposition]
      dsimp [E1]
      linear_combination hq1-(u.value 0)*ht1
    have hd2 : (-Complex.I*x)*E1 x=endpointProfile11 rho u 1*oscKernel x 1-E2 x := by
      rw [profile11_decomposition]
      dsimp [E1,E2]
      linear_combination hq2-(u.value 0)*ht2
    simpa only [mul_assoc] using second_parts_algebra x _ _ _ _ _ hd1 hd2
  simpa only [← he,neg_zero] using hE.neg

end Inflation.Modulation

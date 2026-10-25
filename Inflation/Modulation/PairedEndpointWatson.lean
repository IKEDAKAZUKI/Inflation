import Inflation.Modulation.SmoothEndpointCoefficients
import Inflation.Modulation.GammaAsymptotics

/-! Endpoint asymptotics for the actual normalized real odd solution. The
regular-end contributions cancel using its exact value and derivative at zero. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Modulation
open MeasureTheory Set Filter Topology ComplexConjugate

def pairedEndpoint0 (r M : ℝ) (p : EndpointSmooth) (z : ℝ) : ℂ :=
  endpointProfile0 (r/2) (weightedEndpointData r M p) z+
    endpointProfile0 (-r/2) (oppositeWeightedEndpointData r M p) z

def pairedEndpoint1 (r M : ℝ) (p : EndpointSmooth) (z : ℝ) : ℂ :=
  endpointProfile1 (r/2) (weightedEndpointData r M p) z+
    endpointProfile1 (-r/2) (oppositeWeightedEndpointData r M p) z

def pairedEndpoint11 (r M : ℝ) (p : EndpointSmooth) (z : ℝ) : ℂ :=
  endpointProfile11 (r/2) (weightedEndpointData r M p) z+
    endpointProfile11 (-r/2) (oppositeWeightedEndpointData r M p) z

def pairedGammaModel (r M : ℝ) (k : ℕ) (x : ℝ) : ℂ :=
  legendreEndpointCoefficient r M*gammaModelTransform (r/2) k x+
    conj (legendreEndpointCoefficient r M)*gammaModelTransform (-r/2) k x

def pairedGammaLeading (r M : ℝ) (k : ℕ) (x : ℝ) : ℂ :=
  legendreEndpointCoefficient r M*gammaLeading (r/2) k x+
    conj (legendreEndpointCoefficient r M)*gammaLeading (-r/2) k x

theorem pairedEndpoint0_value (r M : ℝ) (p : EndpointSmooth) (z : ℝ) :
    pairedEndpoint0 r M p z=p.value z*(normalizedLegendreCurve r M).value (1-z) := by
  have he : 1-(1-z)=z := by ring
  dsimp only [pairedEndpoint0,endpointProfile0,weightedEndpointData,oppositeWeightedEndpointData,
    EndpointSmooth.scale,EndpointSmooth.mul,normalizedLegendreCurve,
    SecondOrderCurve.add,SecondOrderCurve.scale,endpointLegendreCurve]
  rw [he,actual_endpoint_decomposition r M z,actual_endpoint_decomposition (-r) M z]
  ring

theorem pairedEndpoint1_value (r M : ℝ) (p : EndpointSmooth) (z : ℝ) :
    pairedEndpoint1 r M p z=(z : ℂ)*p.value z*(normalizedLegendreCurve r M).value (1-z) := by
  have he : pairedEndpoint1 r M p z=(z : ℂ)*pairedEndpoint0 r M p z := by
    dsimp [pairedEndpoint1,pairedEndpoint0,endpointProfile1,endpointProfile0]
    ring
  rw [he,pairedEndpoint0_value]
  ring

@[simp] theorem pairedEndpoint0_one (r M : ℝ) (p : EndpointSmooth) : pairedEndpoint0 r M p 1=0 := by
  rw [pairedEndpoint0_value]
  simp

@[simp] theorem pairedEndpoint1_one (r M : ℝ) (p : EndpointSmooth) : pairedEndpoint1 r M p 1=0 := by
  rw [pairedEndpoint1_value]
  simp

theorem endpointProfile1_hasDerivAt_one (rho : ℝ) (u : EndpointSmooth) :
    HasDerivAt (endpointProfile1 rho u) (endpointProfile11 rho u 1) 1 := by
  have h := ((hasDerivAt_id (1 : ℝ)).ofReal_comp.mul (imaginaryPower_hasDerivAt rho 1 (by norm_num))).mul
    (u.derivative 1 (by norm_num))
  convert! h using 1
  dsimp [endpointProfile11]
  norm_num
  ring

theorem pairedEndpoint11_one (r M : ℝ) (hr : r ≠ 0) (p : EndpointSmooth) :
    pairedEndpoint11 r M p 1= -p.value 1 := by
  have hpair := (endpointProfile1_hasDerivAt_one (r/2) (weightedEndpointData r M p)).add
    (endpointProfile1_hasDerivAt_one (-r/2) (oppositeWeightedEndpointData r M p))
  have hreal := (normalizedLegendreCurve_solves r M (1-1) (by norm_num)).1.scomp 1
    ((hasDerivAt_const 1 (1 : ℝ)).sub (hasDerivAt_id 1))
  have hfun : (fun z : ℝ => (normalizedLegendreCurve r M).value (1-z))=
      (normalizedLegendreCurve r M).value ∘ (fun z => 1-z) := rfl
  have hphysical := (((hasDerivAt_id (1 : ℝ)).ofReal_comp).mul (p.derivative 1 (by norm_num))).mul hreal
  have hf := funext (pairedEndpoint1_value r M p)
  change HasDerivAt (pairedEndpoint1 r M p) (pairedEndpoint11 r M p 1) 1 at hpair
  rw [hf] at hpair
  have he := hpair.unique hphysical
  simpa only [Function.comp_apply,Pi.mul_apply,id_eq,mul_neg_one,Complex.ofReal_one,sub_self,normalizedLegendreCurve_value_zero,
    normalizedLegendreCurve_first_zero r M hr,zero_mul,mul_zero,zero_add,mul_one,
    one_mul,zero_sub,neg_smul,one_smul] using he

theorem pairedEndpoint_integrable (r M : ℝ) (p : EndpointSmooth) :
    IntegrableOn (pairedEndpoint0 r M p) (Icc (0 : ℝ) 1) ∧
    IntegrableOn (pairedEndpoint1 r M p) (Icc (0 : ℝ) 1) :=
  ⟨(endpointProfiles_integrable (r/2) (weightedEndpointData r M p)).1.add
      (endpointProfiles_integrable (-r/2) (oppositeWeightedEndpointData r M p)).1,
    (endpointProfiles_integrable (r/2) (weightedEndpointData r M p)).2.add
      (endpointProfiles_integrable (-r/2) (oppositeWeightedEndpointData r M p)).2⟩

theorem pairedGamma_asymptotic (r M : ℝ) (k : ℕ) :
    Tendsto (fun x : ℝ => (x : ℂ)^(k+1)*pairedGammaModel r M k x-pairedGammaLeading r M k x)
      atTop (𝓝 (0 : ℂ)) := by
  have hp := (tendsto_const_nhds (x := legendreEndpointCoefficient r M)).mul (gammaModel_asymptotic (r/2) k)
  have hm := (tendsto_const_nhds (x := conj (legendreEndpointCoefficient r M))).mul (gammaModel_asymptotic (-r/2) k)
  have h := hp.add hm
  convert! h using 1
  · funext x
    dsimp [pairedGammaModel,pairedGammaLeading]
    ring
  · simp

/-- The normalized odd solution removes the value boundary term at the
regular middle point of the integration interval. -/
theorem paired_watson_order_one (r M : ℝ) (p : EndpointSmooth) :
    Tendsto (fun x : ℝ => (x : ℂ)*oscIntegral (Icc (0 : ℝ) 1) (pairedEndpoint0 r M p) x-
      p.value 0*pairedGammaLeading r M 0 x) atTop (𝓝 (0 : ℂ)) := by
  have hp := endpoint_watson_order_one (r/2) (weightedEndpointData r M p)
  have hm := endpoint_watson_order_one (-r/2) (oppositeWeightedEndpointData r M p)
  have hG := (tendsto_const_nhds (x := p.value 0)).mul (pairedGamma_asymptotic r M 0)
  have h := (hp.add hm).add hG
  convert! h using 1
  · funext x
    have he := oscIntegral_add (Icc (0 : ℝ) 1) _ _
      (endpointProfiles_integrable (r/2) (weightedEndpointData r M p)).1
      (endpointProfiles_integrable (-r/2) (oppositeWeightedEndpointData r M p)).1 x
    change (x : ℂ)*oscIntegral _ (fun z => _+_) x-p.value 0*pairedGammaLeading r M 0 x=_
    rw [he]
    simp only [weightedEndpointData_zero,oppositeWeightedEndpointData_zero]
    have hb := pairedEndpoint0_one r M p
    dsimp [pairedEndpoint0] at hb
    dsimp [pairedGammaModel,pairedGammaLeading]
    linear_combination Complex.I*oscKernel x 1*hb
  · simp

/-- The second-order endpoint estimate retains the explicit derivative
boundary term. For the physical real coefficients it vanishes after taking
 the relevant imaginary part. -/
theorem paired_watson_order_two (r M : ℝ) (hr : r ≠ 0) (p : EndpointSmooth) :
    Tendsto (fun x : ℝ => (x : ℂ)^2*oscIntegral (Icc (0 : ℝ) 1) (pairedEndpoint1 r M p) x-
      p.value 0*pairedGammaLeading r M 1 x+p.value 1*oscKernel x 1) atTop (𝓝 (0 : ℂ)) := by
  have hp := endpoint_watson_order_two (r/2) (weightedEndpointData r M p)
  have hm := endpoint_watson_order_two (-r/2) (oppositeWeightedEndpointData r M p)
  have hG := (tendsto_const_nhds (x := p.value 0)).mul (pairedGamma_asymptotic r M 1)
  have h := (hp.add hm).add hG
  convert! h using 1
  · funext x
    have he := oscIntegral_add (Icc (0 : ℝ) 1) _ _
      (endpointProfiles_integrable (r/2) (weightedEndpointData r M p)).2
      (endpointProfiles_integrable (-r/2) (oppositeWeightedEndpointData r M p)).2 x
    change (x : ℂ)^2*oscIntegral _ (fun z => _+_) x-p.value 0*pairedGammaLeading r M 1 x+p.value 1*oscKernel x 1=_
    rw [he]
    simp only [weightedEndpointData_zero,oppositeWeightedEndpointData_zero]
    have hb0 := pairedEndpoint1_one r M p
    have hb1 := pairedEndpoint11_one r M hr p
    dsimp [pairedEndpoint1] at hb0
    dsimp [pairedEndpoint11] at hb1
    dsimp [pairedGammaModel,pairedGammaLeading]
    linear_combination Complex.I*x*oscKernel x 1*hb0+oscKernel x 1*hb1
  · simp

end Inflation.Modulation

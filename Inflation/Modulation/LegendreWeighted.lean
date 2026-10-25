import Inflation.Modulation.LegendreIntegrability
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Vanishing weighted boundary terms for the actual Legendre solution.
The unweighted endpoint phases remain oscillatory throughout this argument. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Modulation
open MeasureTheory Set Filter Topology ComplexConjugate

def legendreWeightedValue (r M x : ℝ) : ℂ := legendreA x^2*(normalizedLegendreCurve r M).value x

def legendreWeightedFirst (r M x : ℝ) : ℂ :=
  2*legendreA x*legendreB x*(normalizedLegendreCurve r M).value x+
    legendreA x^2*(normalizedLegendreCurve r M).first x

def legendreWeightedSecond (r M x : ℝ) : ℂ :=
  (2*legendreB x^2+((M : ℂ)-6)*legendreA x-(r : ℂ)^2)*(normalizedLegendreCurve r M).value x+
    3*legendreB x*(legendreA x*(normalizedLegendreCurve r M).first x)

def legendreBoundaryValue (r M x : ℝ) : ℂ :=
  legendreA x*legendreB x*(normalizedLegendreCurve r M).value x

def legendreBoundaryFirst (r M x : ℝ) : ℂ :=
  (legendreB x^2-2*legendreA x)*(normalizedLegendreCurve r M).value x+
    legendreB x*(legendreA x*(normalizedLegendreCurve r M).first x)

theorem legendreB_hasDerivAt (x : ℝ) : HasDerivAt legendreB (-2) x := by
  have h := (hasDerivAt_id x).ofReal_comp
  change HasDerivAt (fun y : ℝ => (-2 : ℂ)*(y : ℂ)) (-2) x
  convert! h.const_mul (-2) using 1 ; simp

theorem legendreWeightedValue_hasDerivAt (r M : ℝ) {x : ℝ} (hx : x ∈ Ioo (-1) 1) :
    HasDerivAt (legendreWeightedValue r M) (legendreWeightedFirst r M x) x := by
  have hd := ((legendreA_hasDerivAt x).pow 2).mul (normalizedLegendreCurve_solves r M x hx).1
  convert! hd using 1
  dsimp [legendreWeightedFirst]
  norm_num


theorem legendreWeightedFirst_hasDerivAt (r M : ℝ) {x : ℝ} (hx : x ∈ Ioo (-1) 1) :
    HasDerivAt (legendreWeightedFirst r M) (legendreWeightedSecond r M x) x := by
  have hf := normalizedLegendreCurve_solves r M x hx
  have hA := legendreA_hasDerivAt x
  have hB := legendreB_hasDerivAt x
  have hd := (((hA.const_mul 2).mul hB).mul hf.1).add ((hA.pow 2).mul hf.2.1)
  have hpos : 0<1-x^2 := by nlinarith [hx.1,hx.2]
  have hne : legendreA x ≠ 0 := by
    dsimp [legendreA]
    exact_mod_cast hpos.ne'
  convert! hd using 1
  have he := hf.2.2
  dsimp [legendreC] at he
  dsimp [legendreWeightedSecond]
  norm_num
  have hmul := congrArg (fun w : ℂ => legendreA x*w) he
  field_simp [hne] at hmul ⊢
  linear_combination -hmul

theorem legendreBoundaryValue_hasDerivAt (r M : ℝ) {x : ℝ} (hx : x ∈ Ioo (-1) 1) :
    HasDerivAt (legendreBoundaryValue r M) (legendreBoundaryFirst r M x) x := by
  have hd := ((legendreA_hasDerivAt x).mul (legendreB_hasDerivAt x)).mul
    (normalizedLegendreCurve_solves r M x hx).1
  convert! hd using 1
  dsimp [legendreBoundaryFirst]
  ring

theorem legendre_weighted_operator (r M : ℝ) {x : ℝ} (_hx : x ∈ Ioo (-1) 1) :
    legendreWeightedSecond r M x-3*legendreBoundaryFirst r M x+
      (legendreB x^2-(M : ℂ)*legendreA x+(r : ℂ)^2)*(normalizedLegendreCurve r M).value x=0 := by
  dsimp [legendreWeightedSecond,legendreBoundaryFirst]
  ring

/-- A bounded continuous coefficient multiplies every integrable source term. -/
theorem endpoint_integrable_mul_continuous (f g : ℝ → ℂ)
    (hf : Integrable f endpointMeasure) (hg : ContinuousOn g (Icc (-1 : ℝ) 1)) :
    Integrable (fun x => g x*f x) endpointMeasure := by
  have hf' : IntegrableOn f (Icc (-1 : ℝ) 1) volume := hf
  have h := hf'.mul_continuousOn hg isCompact_Icc
  change IntegrableOn (fun x => g x*f x) (Icc (-1 : ℝ) 1) volume
  simpa only [mul_comm] using h

theorem legendre_weighted_first_integrable (r M : ℝ) (hr : r ≠ 0) :
    Integrable (fun x => legendreA x*(normalizedLegendreCurve r M).first x) endpointMeasure := by
  obtain ⟨C,hC,hbound⟩ := legendre_weighted_derivative_bounded r M hr
  have hc : ContinuousOn (fun x => legendreA x*(normalizedLegendreCurve r M).first x) (Ioo (-1 : ℝ) 1) := by
    intro x hx
    exact ((legendreA_hasDerivAt x).continuousAt.mul
      (normalizedLegendreCurve_solves r M x hx).2.1.continuousAt).continuousWithinAt
  have hi : IntegrableOn (fun x => legendreA x*(normalizedLegendreCurve r M).first x) (Ioo (-1 : ℝ) 1) := by
    apply (integrable_const C).mono' (hc.aestronglyMeasurable measurableSet_Ioo)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact hbound x hx
  exact (integrableOn_Icc_iff_integrableOn_Ioo (by finiteness) (by finiteness)).mpr hi

theorem legendre_weighted_integrals (r M : ℝ) (hr : r ≠ 0) :
    Integrable (legendreWeightedValue r M) endpointMeasure ∧
    Integrable (legendreWeightedFirst r M) endpointMeasure ∧
    Integrable (legendreWeightedSecond r M) endpointMeasure ∧
    Integrable (legendreBoundaryValue r M) endpointMeasure ∧
    Integrable (legendreBoundaryFirst r M) endpointMeasure := by
  have hf := normalizedLegendreCurve_integrable r M hr
  have hg := legendre_weighted_first_integrable r M hr
  have hA : Continuous legendreA := by unfold legendreA;fun_prop
  have hB : Continuous legendreB := by unfold legendreB;fun_prop
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact endpoint_integrable_mul_continuous _ _ hf (hA.pow 2).continuousOn
  · have h1 := endpoint_integrable_mul_continuous _ (fun x => 2*legendreA x*legendreB x) hf (by fun_prop)
    have h2 := endpoint_integrable_mul_continuous _ legendreA hg hA.continuousOn
    convert! h1.add h2 using 1
    funext x
    dsimp [legendreWeightedFirst]
    ring
  · exact (endpoint_integrable_mul_continuous _ _ hf (by fun_prop)).add
      (endpoint_integrable_mul_continuous _ _ hg (by fun_prop))
  · exact endpoint_integrable_mul_continuous _ _ hf (by fun_prop)
  · exact (endpoint_integrable_mul_continuous _ _ hf (by fun_prop)).add
      (endpoint_integrable_mul_continuous _ _ hg (by fun_prop))

end Inflation.Modulation

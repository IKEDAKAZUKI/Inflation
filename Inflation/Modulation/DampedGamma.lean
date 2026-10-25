import Inflation.Modulation.GammaConnection
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! The absolutely convergent Gamma transform with decay 1+i x. The real
frequency is arbitrary. Integrability and differentiation are proved for the
actual integral before solving its first-order frequency equation. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Modulation
open MeasureTheory Set Filter Topology

noncomputable def positiveMeasure : Measure ℝ := volume.restrict (Ioi (0 : ℝ))

def dampedGammaIntegrand (a : ℂ) (x t : ℝ) : ℂ :=
  (t : ℂ)^(a-1)*Complex.exp (-((1+Complex.I*x)*(t : ℂ)))

def dampedGamma (a : ℂ) (x : ℝ) : ℂ := ∫ t,dampedGammaIntegrand a x t ∂positiveMeasure

theorem dampedGamma_norm (a : ℂ) (x t : ℝ) :
    ‖dampedGammaIntegrand a x t‖=‖(t : ℂ)^(a-1)‖*Real.exp (-t) := by
  rw [dampedGammaIntegrand,norm_mul,Complex.norm_exp]
  simp

theorem dampedGamma_measurable (a : ℂ) (x : ℝ) :
    AEStronglyMeasurable (dampedGammaIntegrand a x) positiveMeasure := by
  apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
  intro t ht
  apply ContinuousAt.continuousWithinAt
  have hp : ContinuousAt (fun u : ℝ => (u : ℂ)^(a-1)) t :=
    (continuousAt_cpow_const (Complex.ofReal_mem_slitPlane.mpr ht)).comp
      Complex.continuous_ofReal.continuousAt
  have he : Continuous (fun u : ℝ => Complex.exp (-((1+Complex.I*x)*(u : ℂ)))) := by fun_prop
  exact hp.mul he.continuousAt

/-- Every real frequency is covered by the same integrable Gamma majorant. -/
theorem dampedGamma_integrable (a : ℂ) (ha : 0<a.re) (x : ℝ) :
    Integrable (dampedGammaIntegrand a x) positiveMeasure := by
  have hg := (Complex.GammaIntegral_convergent ha).norm
  apply hg.mono' (dampedGamma_measurable a x)
  filter_upwards with t
  rw [dampedGamma_norm,norm_mul]
  simp [Complex.norm_exp,mul_comm]

theorem dampedGamma_shift (a : ℂ) (x t : ℝ) (ht : 0<t) :
    (t : ℂ)*dampedGammaIntegrand a x t=dampedGammaIntegrand (a+1) x t := by
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  unfold dampedGammaIntegrand
  rw [add_sub_cancel_right]
  have hp : (t : ℂ)^(a-1)*(t : ℂ)=(t : ℂ)^a := by
    simpa only [sub_add_cancel,Complex.cpow_one] using (Complex.cpow_add (a-1) 1 ht0).symm
  rw [← hp]
  ring

theorem dampedGamma_frequency_derivative (a : ℂ) (x t : ℝ) (ht : 0<t) :
    HasDerivAt (fun y => dampedGammaIntegrand a y t)
      (-Complex.I*dampedGammaIntegrand (a+1) x t) x := by
  have hc : HasDerivAt (fun y : ℝ => (y : ℂ)) (1 : ℂ) x := by
    simpa using! (hasDerivAt_id x).ofReal_comp
  have hd := (((((hc.const_mul Complex.I).const_add 1).mul_const (t : ℂ)).neg).cexp).const_mul ((t : ℂ)^(a-1))
  convert! hd using 1
  rw [← dampedGamma_shift a x t ht]
  dsimp [dampedGammaIntegrand]
  ring

/-- Frequency differentiation is justified by a common L1 bound. -/
theorem dampedGamma_hasDerivAt (a : ℂ) (ha : 0<a.re) (x : ℝ) :
    HasDerivAt (dampedGamma a) (-Complex.I*dampedGamma (a+1) x) x := by
  have ha1 : 0<(a+1).re := by simp only [Complex.add_re,Complex.one_re]; linarith
  have hbound := (dampedGamma_integrable (a+1) ha1 0).norm
  have hmeas : ∀ᶠ y in 𝓝 x,AEStronglyMeasurable (dampedGammaIntegrand a y) positiveMeasure :=
    Eventually.of_forall (dampedGamma_measurable a)
  have hdermeas : AEStronglyMeasurable
      (fun t => -Complex.I*dampedGammaIntegrand (a+1) x t) positiveMeasure :=
    (dampedGamma_measurable (a+1) x).const_mul _
  have hb : ∀ᵐ t ∂positiveMeasure,∀ y ∈ (univ : Set ℝ),
      ‖-Complex.I*dampedGammaIntegrand (a+1) y t‖≤‖dampedGammaIntegrand (a+1) 0 t‖ := by
    filter_upwards with t
    intro y _
    simp only [norm_mul,norm_neg,Complex.norm_I,one_mul,dampedGamma_norm]
    exact le_rfl
  have hd : ∀ᵐ t ∂positiveMeasure,∀ y ∈ (univ : Set ℝ),
      HasDerivAt (fun z => dampedGammaIntegrand a z t)
        (-Complex.I*dampedGammaIntegrand (a+1) y t) y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact fun y _ => dampedGamma_frequency_derivative a y t ht
  have hh := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Filter.univ_mem : (univ : Set ℝ) ∈ 𝓝 x) hmeas (dampedGamma_integrable a ha x)
    hdermeas hb hbound hd).2
  simpa only [dampedGamma,integral_const_mul] using! hh

end Inflation.Modulation

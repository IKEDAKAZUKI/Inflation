import Inflation.Modulation.EndpointAlgebra

/-! The convergent Fourier integral in E9 and differentiation of every fixed
order. The endpoint solution enters through its explicit L1 hypothesis. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Modulation
open MeasureTheory Filter Topology Set

noncomputable def endpointMeasure : Measure ℝ := volume.restrict (Icc (-1 : ℝ) 1)

def fourierIntegrand (h : ℝ → ℂ) (n : ℕ) (x xi : ℝ) : ℂ :=
  (Complex.I*(xi : ℂ))^n*h xi*Complex.exp (Complex.I*((x*xi : ℝ) : ℂ))

def fourierMoment (h : ℝ → ℂ) (n : ℕ) (x : ℝ) : ℂ :=
  ∫ xi,fourierIntegrand h n x xi ∂endpointMeasure

theorem fourier_integrand_bound (h : ℝ → ℂ) (n : ℕ) (x xi : ℝ)
    (hxi : xi ∈ Icc (-1 : ℝ) 1) : ‖fourierIntegrand h n x xi‖≤‖h xi‖ := by
  have hp : |xi|^n≤1 := pow_le_one₀ (abs_nonneg xi) (abs_le.mpr hxi)
  have he : ‖Complex.exp (Complex.I*((x*xi : ℝ) : ℂ))‖=1 := by
    rw [Complex.norm_exp]
    simp
  simp only [fourierIntegrand,norm_mul,norm_pow,Complex.norm_I,one_mul,
    Complex.norm_real,Real.norm_eq_abs,he,mul_one]
  exact mul_le_of_le_one_left (norm_nonneg _) hp

theorem fourier_integrand_measurable (h : ℝ → ℂ)
    (hh : AEStronglyMeasurable h endpointMeasure) (n : ℕ) (x : ℝ) :
    AEStronglyMeasurable (fourierIntegrand h n x) endpointMeasure := by
  have hp : Continuous (fun xi : ℝ => (Complex.I*(xi : ℂ))^n) := by fun_prop
  have he : Continuous (fun xi : ℝ => Complex.exp (Complex.I*((x*xi : ℝ) : ℂ))) := by fun_prop
  exact (hp.aestronglyMeasurable.mul hh).mul he.aestronglyMeasurable

theorem fourier_moment_integrable (h : ℝ → ℂ) (hh : Integrable h endpointMeasure)
    (n : ℕ) (x : ℝ) : Integrable (fourierIntegrand h n x) endpointMeasure := by
  apply hh.norm.mono' (fourier_integrand_measurable h hh.aestronglyMeasurable n x)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with xi hxi
  exact fourier_integrand_bound h n x xi hxi

theorem fourier_integrand_hasDerivAt (h : ℝ → ℂ) (n : ℕ) (x xi : ℝ) :
    HasDerivAt (fun y => fourierIntegrand h n y xi) (fourierIntegrand h (n+1) x xi) x := by
  have hc : HasDerivAt (fun y : ℝ => (y : ℂ)) (1 : ℂ) x := by
    simpa only [Function.comp_def,id_eq,Complex.ofReal_one] using! (hasDerivAt_id x).ofReal_comp
  have he := (((hc.mul_const (xi : ℂ)).const_mul Complex.I).cexp).const_mul
    ((Complex.I*(xi : ℂ))^n*h xi)
  convert! he using 1 <;> simp [fourierIntegrand,Complex.ofReal_mul,pow_succ] ; ring

/-- Every fixed-order derivative can be moved under the same finite-domain
absolutely convergent integral. -/
theorem fourier_moment_hasDerivAt (h : ℝ → ℂ) (hh : Integrable h endpointMeasure)
    (n : ℕ) (x : ℝ) : HasDerivAt (fourierMoment h n) (fourierMoment h (n+1) x) x := by
  have hmeas : ∀ᶠ y in 𝓝 x,AEStronglyMeasurable (fourierIntegrand h n y) endpointMeasure :=
    Eventually.of_forall (fun y => fourier_integrand_measurable h hh.aestronglyMeasurable n y)
  have hb : ∀ᵐ xi ∂endpointMeasure,∀ y ∈ (univ : Set ℝ),
      ‖fourierIntegrand h (n+1) y xi‖≤‖h xi‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with xi hxi
    exact fun y _ => fourier_integrand_bound h (n+1) y xi hxi
  have hd : ∀ᵐ xi ∂endpointMeasure,∀ y ∈ (univ : Set ℝ),
      HasDerivAt (fun z => fourierIntegrand h n z xi) (fourierIntegrand h (n+1) y xi) y :=
    Eventually.of_forall (fun xi y _ => fourier_integrand_hasDerivAt h n y xi)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Filter.univ_mem : (univ : Set ℝ) ∈ 𝓝 x)
    hmeas (fourier_moment_integrable h hh n x)
    (fourier_integrand_measurable h hh.aestronglyMeasurable (n+1) x) hb hh.norm hd).2

/-- All derivative moments are continuous on the real line. -/
theorem fourier_moment_continuous (h : ℝ → ℂ) (hh : Integrable h endpointMeasure) (n : ℕ) :
    Continuous (fourierMoment h n) :=
  continuous_iff_continuousAt.mpr (fun x => (fourier_moment_hasDerivAt h hh n x).continuousAt)

def sineTransform (h : ℝ → ℝ) (x : ℝ) : ℝ := ∫ xi,h xi*Real.sin (x*xi) ∂endpointMeasure

/-- The source's real sine transform is the imaginary part of this same
convergent Fourier integral, for every real L1 endpoint function. -/
theorem sineTransform_eq_fourier_im (h : ℝ → ℝ) (hh : Integrable h endpointMeasure) (x : ℝ) :
    sineTransform h x=(fourierMoment (fun xi => (h xi : ℂ)) 0 x).im := by
  have hc : Integrable (fun xi => (h xi : ℂ)) endpointMeasure := Complex.ofRealCLM.integrable_comp hh
  have he := Complex.imCLM.integral_comp_comm (fourier_moment_integrable _ hc 0 x)
  simpa [fourierMoment,fourierIntegrand,sineTransform,Complex.exp_im] using he

theorem sineTransform_hasDerivAt (h : ℝ → ℝ) (hh : Integrable h endpointMeasure) (x : ℝ) :
    HasDerivAt (sineTransform h) (fourierMoment (fun xi => (h xi : ℂ)) 1 x).im x := by
  have hc : Integrable (fun xi => (h xi : ℂ)) endpointMeasure := Complex.ofRealCLM.integrable_comp hh
  have hd := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (fourier_moment_hasDerivAt _ hc 0 x)
  have he : sineTransform h=(fun x => (fourierMoment (fun xi => (h xi : ℂ)) 0 x).im) :=
    funext (sineTransform_eq_fourier_im h hh)
  rw [he]
  exact hd

end Inflation.Modulation

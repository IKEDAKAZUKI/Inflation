import Inflation.Modulation.DampedGamma
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Exact evaluation of the convergent complex-decay Gamma integral used
in the endpoint subtraction argument. The proof solves its frequency ODE. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Modulation
open MeasureTheory Set Filter Topology

noncomputable def gammaPrimitive (a : ℂ) (x t : ℝ) : ℂ :=
  (t : ℂ)^a*Complex.exp (-((1+Complex.I*x)*(t : ℂ)))

theorem gammaPrimitive_hasDerivAt (a : ℂ) (x t : ℝ) (ht : 0<t) :
    HasDerivAt (gammaPrimitive a x)
      (a*dampedGammaIntegrand a x t-(1+Complex.I*x)*dampedGammaIntegrand (a+1) x t) t := by
  have hp : HasDerivAt (fun u : ℝ => (u : ℂ)^a) (a*(t : ℂ)^(a-1)) t := by
    simpa only [mul_one] using!
      ((hasDerivAt_id (t : ℂ)).cpow_const (c := a) (Complex.ofReal_mem_slitPlane.mpr ht)).comp_ofReal
  have hc : HasDerivAt (fun u : ℝ => (u : ℂ)) (1 : ℂ) t := by
    simpa using! (hasDerivAt_id t).ofReal_comp
  have he := ((hc.const_mul (-(1+Complex.I*x))).cexp)
  have hh := hp.mul he
  convert! hh using 1
  · funext u
    dsimp [gammaPrimitive]
    congr 2
    ring
  · rw [← dampedGamma_shift a x t ht]
    dsimp [dampedGammaIntegrand]
    have hpow : (t : ℂ)^(a-1)*(t : ℂ)=(t : ℂ)^a := by
      simpa only [sub_add_cancel,Complex.cpow_one] using (Complex.cpow_add (a-1) 1 (Complex.ofReal_ne_zero.mpr ht.ne')).symm
    rw [← hpow]
    ring_nf

theorem gammaPrimitive_zero (a : ℂ) (ha : 0<a.re) (x : ℝ) : gammaPrimitive a x 0=0 := by
  have ha0 : a ≠ 0 := by
    intro h
    simp [h] at ha
  simp [gammaPrimitive,Complex.zero_cpow ha0]

theorem gammaPrimitive_continuous_zero (a : ℂ) (ha : 0<a.re) (x : ℝ) :
    ContinuousWithinAt (gammaPrimitive a x) (Ici (0 : ℝ)) 0 := by
  have hp := Complex.continuous_ofReal_cpow_const ha
  have he : Continuous (fun t : ℝ => Complex.exp (-((1+Complex.I*x)*(t : ℂ)))) := by fun_prop
  exact (hp.mul he).continuousAt.continuousWithinAt

theorem gammaPrimitive_tends_zero (a : ℂ) (x : ℝ) :
    Tendsto (gammaPrimitive a x) atTop (𝓝 (0 : ℂ)) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have he : (fun t => ‖gammaPrimitive a x t‖)=ᶠ[atTop]
      (fun t : ℝ => t^a.re*Real.exp (-(1*t))) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    simp only [gammaPrimitive,norm_mul,Complex.norm_exp,
      Complex.norm_cpow_eq_rpow_re_of_pos ht]
    simp
  exact (tendsto_congr' he).mpr (by simpa only [neg_mul] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero a.re 1 (by norm_num))

/-- The recurrence is obtained by the actual integrable derivative on (0,infinity). -/
theorem dampedGamma_moment_recurrence (a : ℂ) (ha : 0<a.re) (x : ℝ) :
    (1+Complex.I*x)*dampedGamma (a+1) x=a*dampedGamma a x := by
  have ha1 : 0<(a+1).re := by simp only [Complex.add_re,Complex.one_re]; linarith
  have hi : IntegrableOn (fun t => a*dampedGammaIntegrand a x t-
      (1+Complex.I*x)*dampedGammaIntegrand (a+1) x t) (Ioi (0 : ℝ)) :=
    ((dampedGamma_integrable a ha x).const_mul a).sub
      ((dampedGamma_integrable (a+1) ha1 x).const_mul (1+Complex.I*x))
  have h := integral_Ioi_of_hasDerivAt_of_tendsto
    (gammaPrimitive_continuous_zero a ha x)
    (fun t ht => gammaPrimitive_hasDerivAt a x t ht) hi
    (gammaPrimitive_tends_zero a x)
  rw [gammaPrimitive_zero a ha x,sub_zero] at h
  change (∫ t,(a*dampedGammaIntegrand a x t-(1+Complex.I*x)*dampedGammaIntegrand (a+1) x t) ∂positiveMeasure)=0 at h
  rw [integral_sub ((dampedGamma_integrable a ha x).const_mul a)
    ((dampedGamma_integrable (a+1) ha1 x).const_mul (1+Complex.I*x)),
    integral_const_mul,integral_const_mul] at h
  exact (sub_eq_zero.mp h).symm

@[simp] theorem dampedGamma_zero (a : ℂ) (ha : 0<a.re) : dampedGamma a 0=Complex.Gamma a := by
  rw [Complex.Gamma_eq_integral ha]
  unfold dampedGamma Complex.GammaIntegral positiveMeasure
  apply integral_congr_ae
  filter_upwards with t
  simp [dampedGammaIntegrand,mul_comm]

theorem one_add_imaginary_mem_slit (x : ℝ) : (1+Complex.I*x : ℂ) ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff.mpr
  left
  norm_num

theorem dampedGamma_ODE (a : ℂ) (ha : 0<a.re) (x : ℝ) :
    HasDerivAt (dampedGamma a) ((-Complex.I*a)/(1+Complex.I*x)*dampedGamma a x) x := by
  have hc : (1+Complex.I*x : ℂ) ≠ 0 := Complex.slitPlane_ne_zero (one_add_imaginary_mem_slit x)
  have hh := dampedGamma_hasDerivAt a ha x
  have hm := dampedGamma_moment_recurrence a ha x
  have hv : -Complex.I*dampedGamma (a+1) x=
      (-Complex.I*a)/(1+Complex.I*x)*dampedGamma a x := by
    have he : dampedGamma (a+1) x=a*dampedGamma a x/(1+Complex.I*x) :=
      (eq_div_iff hc).mpr (by simpa only [mul_comm] using hm)
    rw [he]
    ring
  rw [hv] at hh
  exact hh

/-- The convergent half-line Fourier-Laplace model is evaluated for every
real frequency, directly on its integrability domain. -/
theorem dampedGamma_evaluation (a : ℂ) (ha : 0<a.re) (x : ℝ) :
    dampedGamma a x=Complex.Gamma a*(1+Complex.I*x)^(-a) := by
  let C := fun y : ℝ => (1+Complex.I*y : ℂ)^a*dampedGamma a y
  have hd (y : ℝ) : HasDerivAt C 0 y := by
    have hc : HasDerivAt (fun t : ℝ => (1+Complex.I*t : ℂ)) Complex.I y := by
      have h := (hasDerivAt_id y).ofReal_comp
      simpa using! (h.const_mul Complex.I).const_add 1
    have hp : HasDerivAt (fun t : ℝ => (1+Complex.I*t : ℂ)^a)
        (a*(1+Complex.I*y)^(a-1)*Complex.I) y :=
      by
        have hpC := ((((hasDerivAt_id (y : ℂ)).const_mul Complex.I).const_add 1).cpow_const
          (c := a) (one_add_imaginary_mem_slit y)).comp_ofReal
        simpa only [mul_one] using! hpC
    have hh := hp.mul (dampedGamma_ODE a ha y)
    have hne : (1+Complex.I*y : ℂ) ≠ 0 := Complex.slitPlane_ne_zero (one_add_imaginary_mem_slit y)
    have hpow : (1+Complex.I*y : ℂ)^a=(1+Complex.I*y)^(a-1)*(1+Complex.I*y) := by
      simpa only [sub_add_cancel,Complex.cpow_one] using Complex.cpow_add (a-1) 1 hne
    convert! hh using 1
    rw [hpow]
    field_simp
    ring
  have hconst : C x=C 0 := isOpen_univ.is_const_of_deriv_eq_zero (convex_univ.isPreconnected)
    (fun y _ => (hd y).differentiableAt.differentiableWithinAt)
    (fun y _ => (hd y).deriv) (mem_univ _) (mem_univ _)
  have hC0 : C 0=Complex.Gamma a := by simp [C,dampedGamma_zero a ha]
  rw [hC0] at hconst
  have hp : (1+Complex.I*x : ℂ)^(-a)*(1+Complex.I*x)^a=1 := by
    rw [← Complex.cpow_add (-a) a (Complex.slitPlane_ne_zero (one_add_imaginary_mem_slit x))]
    simp
  have he := congrArg (fun u : ℂ => (1+Complex.I*x)^(-a)*u) hconst
  dsimp [C] at he
  rw [← mul_assoc,hp,one_mul] at he
  simpa only [mul_comm] using he

end Inflation.Modulation

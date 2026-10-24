import Inflation.Modulation.DampedGammaEvaluation
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Oscillatory integration by parts and decay for the actual endpoint
remainder integrals. Finite intervals and positive half-lines are explicit. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Modulation
open MeasureTheory Set Filter Topology
open scoped FourierTransform

def oscKernel (x t : ℝ) : ℂ := Complex.exp (-Complex.I*x*t)
def oscIntegral (S : Set ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ := ∫ t in S,f t*oscKernel x t

@[simp] theorem oscKernel_norm (x t : ℝ) : ‖oscKernel x t‖=1 := by
  rw [oscKernel,Complex.norm_exp]
  simp

theorem oscKernel_hasDerivAt (x t : ℝ) :
    HasDerivAt (oscKernel x) (-Complex.I*x*oscKernel x t) t := by
  have hc := (hasDerivAt_id t).ofReal_comp
  convert! (hc.const_mul (-Complex.I*x)).cexp using 1
  dsimp [oscKernel]
  push_cast
  ring

theorem oscIntegral_integrable (S : Set ℝ) (f : ℝ → ℂ)
    (hf : IntegrableOn f S) (x : ℝ) : IntegrableOn (fun t => f t*oscKernel x t) S := by
  exact hf.mul_bdd
    ((show Continuous (oscKernel x) by unfold oscKernel;fun_prop).aestronglyMeasurable)
    (Eventually.of_forall (fun t => (oscKernel_norm x t).le))

/-- Fourier decay of the same set integral, using its zero extension. -/
theorem oscIntegral_tends_zero (S : Set ℝ) (hS : MeasurableSet S) (f : ℝ → ℂ) :
    Tendsto (oscIntegral S f) atTop (𝓝 (0:ℂ)) := by
  let g := S.indicator f
  have ht := (Real.tendsto_integral_exp_smul_cocompact g).mono_left atTop_le_cocompact
  have hs : Tendsto (fun x : ℝ => x/(2*Real.pi)) atTop atTop :=
    Filter.Tendsto.atTop_div_const (by positivity) tendsto_id
  have h := ht.comp hs
  have he (x : ℝ) : (∫ t : ℝ,Real.fourierChar (-(t*(x/(2*Real.pi)))) • g t)=oscIntegral S f x := by
    have hchar (t : ℝ) : (Real.fourierChar (-(t*(x/(2*Real.pi)))):ℂ)=oscKernel x t := by
      rw [Real.fourierChar_apply]
      unfold oscKernel
      congr 1
      push_cast
      field_simp [Real.pi_ne_zero]
      <;> ring
    simp only [Circle.smul_def,hchar,smul_eq_mul]
    rw [show (fun t => oscKernel x t*g t)=S.indicator (fun t => oscKernel x t*f t) from by
      funext t;by_cases hmem:t∈S <;> simp [g,hmem]]
    rw [integral_indicator hS]
    simp only [oscIntegral,mul_comm]
  simpa only [Function.comp_def,he] using h

theorem oscIntegral_add (S : Set ℝ) (f g : ℝ → ℂ)
    (hf : IntegrableOn f S) (hg : IntegrableOn g S) (x : ℝ) :
    oscIntegral S (fun t => f t+g t) x=oscIntegral S f x+oscIntegral S g x := by
  unfold oscIntegral
  simp_rw [add_mul]
  exact integral_add (oscIntegral_integrable S f hf x) (oscIntegral_integrable S g hg x)

theorem oscIntegral_const_mul (S : Set ℝ) (f : ℝ → ℂ) (c : ℂ) (x : ℝ) :
    oscIntegral S (fun t => c*f t) x=c*oscIntegral S f x := by
  unfold oscIntegral
  simp_rw [mul_assoc]
  exact integral_const_mul _ _

/-- First integration by parts with actual one-sided boundary limits. -/
theorem oscIntegral_finite_parts (f fp : ℝ → ℂ) (a b : ℝ) (hab : a<b)
    (hf : IntegrableOn f (Icc a b)) (hfp : IntegrableOn fp (Icc a b))
    (hd : ∀ t ∈ Ioo a b,HasDerivAt f (fp t) t)
    (fa fb : ℂ) (ha : Tendsto f (𝓝[>] a) (𝓝 fa)) (hb : Tendsto f (𝓝[<] b) (𝓝 fb)) (x : ℝ) :
    (-Complex.I*x)*oscIntegral (Icc a b) f x=
      fb*oscKernel x b-fa*oscKernel x a-oscIntegral (Icc a b) fp x := by
  have hi := (oscIntegral_integrable _ fp hfp x).add
    ((oscIntegral_integrable _ f hf x).const_mul (-Complex.I*x))
  have hdprod (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt (fun u => f u*oscKernel x u)
        (fp t*oscKernel x t+(-Complex.I*x)*(f t*oscKernel x t)) t := by
    convert! (hd t ht).mul (oscKernel_hasDerivAt x t) using 1
    ring
  have hl := ha.mul ((oscKernel_hasDerivAt x a).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hr := hb.mul ((oscKernel_hasDerivAt x b).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hab hdprod
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr hi) hl hr
  rw [intervalIntegral.integral_of_le hab.le,← integral_Icc_eq_integral_Ioc,
    integral_add (oscIntegral_integrable _ fp hfp x) ((oscIntegral_integrable _ f hf x).const_mul _),
    integral_const_mul] at h
  dsimp [oscIntegral]
  try simp only [Pi.mul_apply] at h
  linear_combination h

/-- The improper half-line integration has a vanishing physical endpoint at infinity. -/
theorem oscIntegral_tail_parts (f fp : ℝ → ℂ) (a : ℝ)
    (hcont : ContinuousWithinAt f (Ici a) a)
    (hf : IntegrableOn f (Ioi a)) (hfp : IntegrableOn fp (Ioi a))
    (hd : ∀ t ∈ Ioi a,HasDerivAt f (fp t) t)
    (hlim : Tendsto f atTop (𝓝 (0:ℂ))) (x : ℝ) :
    (-Complex.I*x)*oscIntegral (Ioi a) f x=
      -f a*oscKernel x a-oscIntegral (Ioi a) fp x := by
  have hi := (oscIntegral_integrable _ fp hfp x).add
    ((oscIntegral_integrable _ f hf x).const_mul (-Complex.I*x))
  have hdprod (t : ℝ) (ht : t ∈ Ioi a) :
      HasDerivAt (fun u => f u*oscKernel x u)
        (fp t*oscKernel x t+(-Complex.I*x)*(f t*oscKernel x t)) t := by
    convert! (hd t ht).mul (oscKernel_hasDerivAt x t) using 1
    ring
  have hprodlim : Tendsto (fun t => f t*oscKernel x t) atTop (𝓝 (0:ℂ)) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [norm_mul,oscKernel_norm,mul_one,norm_zero] using hlim.norm
  have h := integral_Ioi_of_hasDerivAt_of_tendsto
    (hcont.mul (oscKernel_hasDerivAt x a).continuousAt.continuousWithinAt)
    hdprod hi hprodlim
  rw [integral_add (oscIntegral_integrable _ fp hfp x)
    ((oscIntegral_integrable _ f hf x).const_mul _),integral_const_mul,zero_sub] at h
  dsimp [oscIntegral]
  try simp only [Pi.mul_apply] at h
  linear_combination h

end Inflation.Modulation

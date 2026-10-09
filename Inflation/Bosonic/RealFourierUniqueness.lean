import Mathlib.Analysis.Distribution.TemperedDistribution

/-! Uniqueness of the ordinary Fourier integral on real-line L1.
No continuity of an arbitrary L1 representative is assumed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open MeasureTheory FourierTransform SchwartzMap
open scoped FourierTransform ENNReal Topology

lemma real_integral_fourier_flip (f g : ℝ → ℂ)
    (hf : Integrable f) (hg : Integrable g) :
    (∫ t : ℝ, 𝓕 f t * g t) = ∫ x : ℝ, f x * 𝓕 g x := by
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (L := innerₗ ℝ) Real.continuous_fourierChar continuous_inner hf hg
  simpa only [Real.fourier_eq, VectorFourier.fourierIntegral, innerₗ_apply_apply, smul_eq_mul, LinearMap.flip_apply, real_inner_comm] using h

/-- Vanishing ordinary Fourier integrals imply equality to zero almost everywhere. -/
theorem real_integrable_fourier_zero (f : ℝ → ℂ) (hf : Integrable f)
    (hz : ∀ t : ℝ, 𝓕 f t = 0) : f =ᵐ[volume] 0 := by
  have htest (g : 𝓢(ℝ, ℂ)) : (∫ x : ℝ, g x * f x)=0 := by
    let k : 𝓢(ℝ, ℂ) := 𝓕⁻ g
    have h := real_integral_fourier_flip f k hf k.integrable
    simp only [hz, zero_mul, integral_zero] at h
    have hk : ∀ x : ℝ, 𝓕 (k : ℝ → ℂ) x = g x := by
      intro x
      have hi : (𝓕 (𝓕⁻ g : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ))=g := fourier_fourierInv_eq g
      exact congrArg (fun h : 𝓢(ℝ, ℂ) => h x) hi
    simpa only [hk, mul_comm] using h.symm
  apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hf.locallyIntegrable
  intro g hg hcompact
  have hc : HasCompactSupport (Complex.ofRealCLM ∘ g) := hcompact.comp_left rfl
  have hs := Complex.ofRealCLM.contDiff.comp hg
  simpa using htest (hc.toSchwartzMap hs)

end Inflation.Bosonic

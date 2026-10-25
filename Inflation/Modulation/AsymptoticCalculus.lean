import Inflation.Modulation.ActualAdjoint

/-! Bounded oscillatory factors and products of asymptotic approximations. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Modulation
open Filter Topology

theorem bounded_mul_zero {E : Type*} [NormedCommRing E] {α : Type*}
    (l : Filter α) (f g : α → E) (C : ℝ)
    (hf : Tendsto f l (𝓝 0)) (hg : ∀ x, ‖g x‖ ≤ C) :
    Tendsto (fun x => f x * g x) l (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hh : Tendsto (fun x => ‖f x‖ * C) l (𝓝 (0 : ℝ)) := by
    simpa only [norm_zero,zero_mul] using hf.norm.mul_const C
  exact squeeze_zero (fun x => norm_nonneg _) (fun x =>
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hg x) (norm_nonneg _))) hh

theorem bounded_approx_product {E : Type*} [NormedCommRing E] {α : Type*}
    (l : Filter α) (f g F G : α → E) (CF CG : ℝ)
    (hf : Tendsto (fun x => f x-F x) l (𝓝 0))
    (hg : Tendsto (fun x => g x-G x) l (𝓝 0))
    (hF : ∀ x, ‖F x‖ ≤ CF) (hG : ∀ x, ‖G x‖ ≤ CG) :
    Tendsto (fun x => f x*g x-F x*G x) l (𝓝 0) := by
  have h1 := bounded_mul_zero l (fun x => f x-F x) G CG hf hG
  have h2 := bounded_mul_zero l (fun x => g x-G x) F CF hg hF
  have h := ((hf.mul hg).add h1).add h2
  convert! h using 1
  · funext x
    ring
  · simp

def unitPhase (x : ℝ) : ℂ := Complex.exp (Complex.I*x)

 @[simp] theorem unitPhase_norm (x : ℝ) : ‖unitPhase x‖=1 := by
  simp [unitPhase,Complex.norm_exp]

theorem unitPhase_mul_zero (f : ℝ → ℂ) (h : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun x => unitPhase x*f x) atTop (𝓝 0) := by
  simpa only [mul_comm] using bounded_mul_zero atTop f unitPhase 1 h (fun x => (unitPhase_norm x).le)

theorem approx_div_real_zero (f F : ℝ → ℝ) (C : ℝ)
    (h : Tendsto (fun x => f x-F x) atTop (𝓝 0))
    (hF : ∀ x, ‖F x‖≤C) : Tendsto (fun x => f x/x) atTop (𝓝 0) := by
  have hi : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have h1 := h.mul hi
  have h2 := bounded_mul_zero atTop (fun x : ℝ => x⁻¹) F C hi hF
  have hh := h1.add h2
  convert! hh using 1
  · funext x
    ring
  · simp

theorem approx_div_complex_zero (f F : ℝ → ℂ) (C : ℝ)
    (h : Tendsto (fun x => f x-F x) atTop (𝓝 0))
    (hF : ∀ x, ‖F x‖≤C) : Tendsto (fun x => f x/(x : ℂ)) atTop (𝓝 0) := by
  have hi : Tendsto (fun x : ℝ => (x : ℂ)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Complex.ofReal_inv,Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp tendsto_inv_atTop_zero
  have h1 := h.mul hi
  have h2 := bounded_mul_zero atTop (fun x : ℝ => (x : ℂ)⁻¹) F C hi hF
  have hh := h1.add h2
  convert! hh using 1
  · funext x
    ring
  · simp

end Inflation.Modulation

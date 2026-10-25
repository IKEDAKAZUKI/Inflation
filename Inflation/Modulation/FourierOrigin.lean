import Inflation.Modulation.ActualAdjoint
import Mathlib.Analysis.Calculus.LHopital

/-! Removable one-sided limits of the actual Fourier jets. L'Hopital's rule
is applied to the smooth scalar functions before any singular row is formed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Modulation
open MeasureTheory Set Filter Topology

theorem physicalFourierJet_continuous (r m : ℝ) (hr : r ≠ 0) (n : ℕ) :
    Continuous (physicalFourierJet r m n) :=
  continuous_iff_continuousAt.mpr (fun x => (physicalFourierJet_hasDerivAt r m hr n x).continuousAt)

theorem physicalFourierJet_even_origin (r m : ℝ) (hr : r ≠ 0) (n : ℕ)
    (hn : n=0 ∨ n=2) : physicalFourierJet r m n 0=0 := by
  let h := (normalizedLegendreCurve r (physicalMassSq r m)).value
  have hi := fourier_moment_integrable h (normalizedLegendreCurve_integrable r _ hr) n 0
  have he := Complex.imCLM.integral_comp_comm hi
  change (∫ xi,(fourierIntegrand h n 0 xi).im ∂endpointMeasure)=physicalFourierJet r m n 0 at he
  rw [← he]
  apply integral_eq_zero_of_ae
  have hmem : ∀ᵐ xi ∂endpointMeasure,xi ∈ Ioo (-1 : ℝ) 1 := by
    unfold endpointMeasure
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hmem] with xi hxi
  have hreal := normalizedLegendreCurve_real r (physicalMassSq r m) xi hxi
  change (((h xi).re : ℂ)=h xi) at hreal
  rw [fourierIntegrand,← hreal]
  rcases hn with rfl|rfl <;> simp [pow_two,Complex.mul_im,Complex.mul_re]

theorem physicalFourierJet_origin_relation (r m : ℝ) (hr : r ≠ 0) :
    (physicalMassSq r m+10)*physicalFourierJet r m 3 0+
      (m^2+6)*physicalFourierJet r m 1 0=0 := by
  let B := physicalFourierJet r m
  have h0 := physicalFourierJet_hasDerivAt r m hr 0 0
  have h1 := physicalFourierJet_hasDerivAt r m hr 1 0
  have h2 := physicalFourierJet_hasDerivAt r m hr 2 0
  have h3 := physicalFourierJet_hasDerivAt r m hr 3 0
  have h4 := physicalFourierJet_hasDerivAt r m hr 4 0
  have hx := hasDerivAt_id (0 : ℝ)
  have hd := (((((hx.pow 2).mul h4).add ((hx.const_mul 6).mul h3)).add
    ((((hx.pow 2).const_mul 2).add_const (physicalMassSq r m+4)).mul h2)).add
    ((hx.const_mul 6).mul h1)).add (((hx.pow 2).add_const (m^2)).mul h0)
  have hf : (fun x => x^2*B 4 x+6*x*B 3 x+(2*x^2+physicalMassSq r m+4)*B 2 x+
      6*x*B 1 x+(x^2+m^2)*B 0 x)=(fun _ : ℝ => 0) :=
    funext (physicalFourierJet_equation r m hr)
  have hder : HasDerivAt (fun x => x^2*B 4 x+6*x*B 3 x+(2*x^2+physicalMassSq r m+4)*B 2 x+
      6*x*B 1 x+(x^2+m^2)*B 0 x)
      ((physicalMassSq r m+10)*B 3 0+(m^2+6)*B 1 0) 0 := by
    convert! hd using 1
    · funext x
      dsimp [B]
      ring
    · norm_num
      dsimp [B]
      ring
  rw [hf] at hder
  exact hder.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))

theorem quotient_at_origin (f : ℝ → ℝ) (a : ℝ) (hf0 : f 0=0)
    (hf : HasDerivAt f a 0) :
    Tendsto (fun x => f x/x) (𝓝[>] (0 : ℝ)) (𝓝 a) := by
  simpa only [zero_add,hf0,sub_zero,smul_eq_mul,div_eq_inv_mul] using hf.tendsto_slope_zero_right

theorem physicalFourierJet_origin_quotients (r m : ℝ) (hr : r ≠ 0) :
    Tendsto (fun x => physicalFourierJet r m 0 x/x) (𝓝[>] (0 : ℝ))
      (𝓝 (physicalFourierJet r m 1 0)) ∧
    Tendsto (fun x => physicalFourierJet r m 2 x/x) (𝓝[>] (0 : ℝ))
      (𝓝 (physicalFourierJet r m 3 0)) :=
  ⟨quotient_at_origin _ _ (physicalFourierJet_even_origin r m hr 0 (Or.inl rfl))
      (physicalFourierJet_hasDerivAt r m hr 0 0),
    quotient_at_origin _ _ (physicalFourierJet_even_origin r m hr 2 (Or.inr rfl))
      (physicalFourierJet_hasDerivAt r m hr 2 0)⟩

theorem physicalFourierJet_cubic_quotient (r m : ℝ) (hr : r ≠ 0) :
    Tendsto (fun x => (physicalFourierJet r m 0 x-x*physicalFourierJet r m 1 x)/x^3)
      (𝓝[>] (0 : ℝ)) (𝓝 (-physicalFourierJet r m 3 0/3)) := by
  let B := physicalFourierJet r m
  have hd (x : ℝ) : HasDerivAt (fun t => B 0 t-t*B 1 t) (-x*B 2 x) x := by
    convert! (physicalFourierJet_hasDerivAt r m hr 0 x).sub
      ((hasDerivAt_id x).mul (physicalFourierJet_hasDerivAt r m hr 1 x)) using 1
    dsimp only [B,id_eq]
    ring
  have hden (x : ℝ) : HasDerivAt (fun t : ℝ => t^3) (3*x^2) x := by
    simpa only [Pi.pow_apply,id_eq,Nat.cast_ofNat,Nat.reduceSub,mul_one] using! (hasDerivAt_id x).pow 3
  have hq := ((physicalFourierJet_origin_quotients r m hr).2.neg).div_const 3
  have hdiv : Tendsto (fun x => (-x*B 2 x)/(3*x^2)) (𝓝[>] (0 : ℝ))
      (𝓝 (-B 3 0/3)) := by
    apply hq.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx0 : x ≠ 0 := ne_of_gt hx
    dsimp [B]
    field_simp

  apply HasDerivAt.lhopital_zero_nhdsGT
    (Eventually.of_forall hd) (Eventually.of_forall hden) _ _ _ hdiv
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ (ne_of_gt hx))
  · have h := ((physicalFourierJet_continuous r m hr 0).sub
      (continuous_id.mul (physicalFourierJet_continuous r m hr 1))).tendsto (0 : ℝ)
    simpa only [B,Pi.sub_apply,Pi.mul_apply,id_eq,physicalFourierJet_even_origin r m hr 0 (Or.inl rfl),zero_mul,sub_zero] using!
      h.mono_left nhdsWithin_le_nhds
  · simpa only [Pi.pow_apply,id_eq,zero_pow (by decide : 3 ≠ 0)] using!
      ((continuous_id.pow 3).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds

end Inflation.Modulation

import Inflation.Modulation.LegendreWeighted

/-! The three vanishing endpoint terms required by the two integrations by
parts. Bounds are proved for the constructed oscillatory Legendre solution. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Modulation
open MeasureTheory Set Filter Topology

theorem legendre_coefficient_norms (x : ℝ) (hx : x ∈ Ioo (-1) 1) :
    ‖legendreA x‖≤1 ∧ ‖legendreB x‖≤2 := by
  have hA : 0<1-x^2 := by nlinarith [hx.1,hx.2]
  have hAx : legendreA x=((1-x^2 : ℝ) : ℂ) := by push_cast;rfl
  constructor
  · rw [hAx,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hA]
    nlinarith [sq_nonneg x]
  · simp only [legendreB,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    norm_num
    have habs : |x|≤1 := abs_le.mpr ⟨hx.1.le,hx.2.le⟩
    linarith

theorem legendre_boundary_bounds (r M : ℝ) (hr : r ≠ 0) :
    ∃ C : ℝ,0<C ∧ ∀ x ∈ Ioo (-1 : ℝ) 1,
      ‖legendreWeightedValue r M x‖≤C*‖legendreA x‖ ∧
      ‖legendreWeightedFirst r M x‖≤C*‖legendreA x‖ ∧
      ‖legendreBoundaryValue r M x‖≤C*‖legendreA x‖ := by
  obtain ⟨C0,hC0,h0⟩ := normalizedLegendreCurve_bounded r M hr
  obtain ⟨C1,hC1,h1⟩ := legendre_weighted_derivative_bounded r M hr
  refine ⟨4*C0+C1+1,by positivity,?_⟩
  intro x hx
  have hA := (legendre_coefficient_norms x hx).1
  have hB := (legendre_coefficient_norms x hx).2
  have hh := h0 x hx
  have hh1 := h1 x hx
  have hab : ‖legendreB x*(normalizedLegendreCurve r M).value x‖≤2*C0 := by
    rw [norm_mul]
    exact mul_le_mul hB hh (norm_nonneg _) (by norm_num)
  have hac : ‖legendreA x*(normalizedLegendreCurve r M).value x‖≤C0 := by
    rw [norm_mul]
    simpa only [one_mul] using mul_le_mul hA hh (norm_nonneg _) (by norm_num : (0 : ℝ)≤1)
  refine ⟨?_,?_,?_⟩
  · have he : legendreWeightedValue r M x=legendreA x*(legendreA x*(normalizedLegendreCurve r M).value x) := by
      dsimp [legendreWeightedValue];ring
    rw [he,norm_mul]
    have hm := mul_le_mul_of_nonneg_left hac (norm_nonneg (legendreA x))
    nlinarith [norm_nonneg (legendreA x)]
  · have he : legendreWeightedFirst r M x=legendreA x*
        (2*(legendreB x*(normalizedLegendreCurve r M).value x)+legendreA x*(normalizedLegendreCurve r M).first x) := by
      dsimp [legendreWeightedFirst];ring
    have hb : ‖2*(legendreB x*(normalizedLegendreCurve r M).value x)+
        legendreA x*(normalizedLegendreCurve r M).first x‖≤4*C0+C1 := by
      have hn := norm_add_le (2*(legendreB x*(normalizedLegendreCurve r M).value x))
        (legendreA x*(normalizedLegendreCurve r M).first x)
      rw [norm_mul] at hn
      norm_num at hn
      rw [norm_mul] at hab hh1
      linarith
    rw [he,norm_mul]
    have hm := mul_le_mul_of_nonneg_left hb (norm_nonneg (legendreA x))
    nlinarith [norm_nonneg (legendreA x)]
  · have he : legendreBoundaryValue r M x=legendreA x*(legendreB x*(normalizedLegendreCurve r M).value x) := by
      dsimp [legendreBoundaryValue];ring
    rw [he,norm_mul]
    have hm := mul_le_mul_of_nonneg_left hab (norm_nonneg (legendreA x))
    nlinarith [norm_nonneg (legendreA x)]

theorem boundary_limit_from_weight (f : ℝ → ℂ) (C : ℝ)
    (hb : ∀ x ∈ Ioo (-1 : ℝ) 1,‖f x‖≤C*‖legendreA x‖) :
    Tendsto f (𝓝[>] (-1 : ℝ)) (𝓝 (0 : ℂ)) ∧ Tendsto f (𝓝[<] (1 : ℝ)) (𝓝 (0 : ℂ)) := by
  have hA : Continuous legendreA := by unfold legendreA;fun_prop
  have hleft : Tendsto legendreA (𝓝[>] (-1 : ℝ)) (𝓝 (0 : ℂ)) := by
    simpa [legendreA] using (hA.tendsto (-1)).mono_left nhdsWithin_le_nhds
  have hright : Tendsto legendreA (𝓝[<] (1 : ℝ)) (𝓝 (0 : ℂ)) := by
    simpa [legendreA] using (hA.tendsto 1).mono_left nhdsWithin_le_nhds
  constructor
  · have hc : Tendsto (fun x => C*‖legendreA x‖) (𝓝[>] (-1 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa only [norm_zero,mul_zero] using tendsto_const_nhds.mul hleft.norm
    apply squeeze_zero_norm' ?_ hc
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (-1 : ℝ)<1)] with x hx
    exact hb x hx
  · have hc : Tendsto (fun x => C*‖legendreA x‖) (𝓝[<] (1 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa only [norm_zero,mul_zero] using tendsto_const_nhds.mul hright.norm
    apply squeeze_zero_norm' ?_ hc
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ)<1)] with x hx
    exact hb x hx

theorem legendre_actual_boundary_limits (r M : ℝ) (hr : r ≠ 0) :
    (Tendsto (legendreWeightedValue r M) (𝓝[>] (-1 : ℝ)) (𝓝 (0 : ℂ)) ∧
      Tendsto (legendreWeightedValue r M) (𝓝[<] (1 : ℝ)) (𝓝 (0 : ℂ))) ∧
    (Tendsto (legendreWeightedFirst r M) (𝓝[>] (-1 : ℝ)) (𝓝 (0 : ℂ)) ∧
      Tendsto (legendreWeightedFirst r M) (𝓝[<] (1 : ℝ)) (𝓝 (0 : ℂ))) ∧
    (Tendsto (legendreBoundaryValue r M) (𝓝[>] (-1 : ℝ)) (𝓝 (0 : ℂ)) ∧
      Tendsto (legendreBoundaryValue r M) (𝓝[<] (1 : ℝ)) (𝓝 (0 : ℂ))) := by
  obtain ⟨C,_,hb⟩ := legendre_boundary_bounds r M hr
  exact ⟨boundary_limit_from_weight _ C (fun x hx => (hb x hx).1),
    boundary_limit_from_weight _ C (fun x hx => (hb x hx).2.1),
    boundary_limit_from_weight _ C (fun x hx => (hb x hx).2.2)⟩

end Inflation.Modulation

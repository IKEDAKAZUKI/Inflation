import Inflation.Modulation.LegendreParity
import Inflation.Modulation.FourierDifferentiation

/-! The actual real odd endpoint solution is integrable on the full source
Fourier interval. Its derivatives are paired with the original vanishing
Legendre weight before integration by parts. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Modulation
open MeasureTheory Set Filter Topology ComplexConjugate

theorem normalizedLegendreCurve_integrable (r M : ℝ) (hr : r ≠ 0) :
    Integrable (normalizedLegendreCurve r M).value endpointMeasure := by
  have hc : ContinuousOn (normalizedLegendreCurve r M).value (Ioo (-1 : ℝ) 1) :=
    fun x hx => (normalizedLegendreCurve_solves r M x hx).1.continuousAt.continuousWithinAt
  obtain ⟨C,hC,hbound⟩ := normalizedLegendreCurve_bounded r M hr
  have hi : IntegrableOn (normalizedLegendreCurve r M).value (Ioo (-1 : ℝ) 1) := by
    apply (integrable_const C : Integrable (fun _ : ℝ => C) (volume.restrict (Ioo (-1 : ℝ) 1))).mono'
      (hc.aestronglyMeasurable measurableSet_Ioo)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact hbound x hx
  exact (integrableOn_Icc_iff_integrableOn_Ioo (by simp) (by simp)).mpr hi

theorem realOddLegendre_integrable (r M : ℝ) (hr : r ≠ 0) :
    Integrable (realOddLegendre r M) endpointMeasure :=
  Complex.reCLM.integrable_comp (normalizedLegendreCurve_integrable r M hr)

/-- The source's Fourier integral and every differentiated moment now have
an explicitly constructed input function and discharged L1 hypotheses. -/
theorem actual_legendre_fourier_hasDerivAt (r M : ℝ) (hr : r ≠ 0) (n : ℕ) (x : ℝ) :
    HasDerivAt (fourierMoment (normalizedLegendreCurve r M).value n)
      (fourierMoment (normalizedLegendreCurve r M).value (n+1) x) x :=
  fourier_moment_hasDerivAt _ (normalizedLegendreCurve_integrable r M hr) n x

theorem actual_legendre_sine_hasDerivAt (r M : ℝ) (hr : r ≠ 0) (x : ℝ) :
    HasDerivAt (sineTransform (realOddLegendre r M))
      (fourierMoment (fun xi => (realOddLegendre r M xi : ℂ)) 1 x).im x :=
  sineTransform_hasDerivAt _ (realOddLegendre_integrable r M hr) x

theorem endpointFunctionFirst_bounded_unit (kappa M : ℝ) :
    ∃ C : ℝ,0<C ∧ ∀ z ∈ Icc (0 : ℝ) 1,‖endpointFunctionFirst kappa M z‖≤C := by
  have hc : ContinuousOn (fun z : ℝ => ‖endpointFunctionFirst kappa M z‖) (Icc 0 1) := by
    intro z hz
    have hnorm : ‖(z : ℂ)‖<2 := by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hz.1]
      linarith [hz.2]
    exact ((endpointFunctionFirst_hasDerivAt kappa M hnorm).continuousAt.comp
      Complex.continuous_ofReal.continuousAt).norm.continuousWithinAt
  obtain ⟨v,hv,hmax⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).exists_isMaxOn
    ⟨0,by norm_num⟩ hc
  refine ⟨‖endpointFunctionFirst kappa M v‖+1,by positivity,?_⟩
  intro z hz
  have h := hmax hz
  change ‖endpointFunctionFirst kappa M z‖≤‖endpointFunctionFirst kappa M v‖ at h
  linarith

theorem endpoint_weighted_derivative (kappa M : ℝ) {z : ℝ} (hz : z ∈ Ioo 0 2) :
    (endpointG z : ℂ)*endpointModeFirst kappa M z=
      endpointPhase kappa z*((endpointG z : ℂ)*endpointFunctionFirst kappa M z+
        Complex.I*kappa*endpointFunction kappa M z) := by
  have hg : (endpointG z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (endpointG_pos hz).ne'
  dsimp [endpointModeFirst,endpointLogDerivative]
  field_simp [hg]


theorem endpoint_weighted_derivative_bounded (kappa M : ℝ) :
    ∃ C : ℝ,0<C ∧ ∀ z ∈ Ioc (0 : ℝ) 1,‖(endpointG z : ℂ)*endpointModeFirst kappa M z‖≤C := by
  obtain ⟨C0,hC0,h0⟩ := endpointFunction_bounded_unit kappa M
  obtain ⟨C1,hC1,h1⟩ := endpointFunctionFirst_bounded_unit kappa M
  refine ⟨C1+|kappa| *C0,by positivity,?_⟩
  intro z hz
  have hz2 : z ∈ Ioo (0 : ℝ) 2 := ⟨hz.1,by linarith [hz.2]⟩
  have hg : |endpointG z|≤1 := by
    rw [abs_of_pos (endpointG_pos hz2)]
    dsimp [endpointG]
    nlinarith [sq_nonneg (z-1)]
  rw [endpoint_weighted_derivative kappa M hz2,norm_mul,endpointPhase_norm,one_mul]
  calc
    _ ≤ ‖(endpointG z : ℂ)*endpointFunctionFirst kappa M z‖+‖Complex.I*kappa*endpointFunction kappa M z‖ := norm_add_le _ _
    _ ≤ C1+|kappa| *C0 := by
      simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,one_mul]
      have hF := h0 z ⟨hz.1.le,hz.2⟩
      have hF1 := h1 z ⟨hz.1.le,hz.2⟩
      gcongr
      calc
        |endpointG z| *‖endpointFunctionFirst kappa M z‖ ≤ 1*C1 :=
          mul_le_mul hg hF1 (norm_nonneg _) (by norm_num)
        _ = _ := one_mul _

/-- The singular derivative is controlled after multiplication by its
original Legendre weight, at both endpoints of the actual odd solution. -/
theorem legendre_weighted_derivative_bounded (r M : ℝ) (hr : r ≠ 0) :
    ∃ C : ℝ,0<C ∧ ∀ x ∈ Ioo (-1 : ℝ) 1,
      ‖legendreA x*(normalizedLegendreCurve r M).first x‖≤C := by
  obtain ⟨Cp,hCp,hp⟩ := endpoint_weighted_derivative_bounded r M
  obtain ⟨Cm,hCm,hm⟩ := endpoint_weighted_derivative_bounded (-r) M
  let C := ‖legendreEndpointCoefficient r M‖*(Cp+Cm)+1
  have hright (x : ℝ) (hx : x ∈ Ioo (-1 : ℝ) 1) (hx0 : 0≤x) :
      ‖legendreA x*(normalizedLegendreCurve r M).first x‖≤C := by
    have hz : 1-x ∈ Ioc (0 : ℝ) 1 := ⟨by linarith [hx.2],by linarith⟩
    have hA : legendreA x=(endpointG (1-x) : ℂ) := by
      dsimp [legendreA,endpointG]
      push_cast
      ring
    have hpz := hp (1-x) hz
    have hmz := hm (1-x) hz
    have he : legendreA x*(normalizedLegendreCurve r M).first x=
        -legendreEndpointCoefficient r M*((endpointG (1-x) : ℂ)*endpointModeFirst r M (1-x))-
        conj (legendreEndpointCoefficient r M)*((endpointG (1-x) : ℂ)*endpointModeFirst (-r) M (1-x)) := by
      rw [hA]
      dsimp [normalizedLegendreCurve,SecondOrderCurve.add,SecondOrderCurve.scale,endpointLegendreCurve]
      ring
    rw [he]
    calc
      _ ≤ ‖legendreEndpointCoefficient r M‖*‖(endpointG (1-x) : ℂ)*endpointModeFirst r M (1-x)‖+
          ‖legendreEndpointCoefficient r M‖*‖(endpointG (1-x) : ℂ)*endpointModeFirst (-r) M (1-x)‖ := by
        simpa only [norm_neg,norm_mul,Complex.norm_conj] using norm_sub_le
          (-legendreEndpointCoefficient r M*((endpointG (1-x) : ℂ)*endpointModeFirst r M (1-x)))
          (conj (legendreEndpointCoefficient r M)*((endpointG (1-x) : ℂ)*endpointModeFirst (-r) M (1-x)))
      _ ≤ C := by dsimp [C];nlinarith [norm_nonneg (legendreEndpointCoefficient r M)]
  refine ⟨C,by dsimp [C];positivity,?_⟩
  intro x hx
  by_cases hx0 : 0≤x
  · exact hright x hx hx0
  · have hn : -x ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.2],by linarith [hx.1]⟩
    have h := hright (-x) hn (by linarith)
    rw [(normalizedLegendreCurve_odd r M hr hx).2] at h
    simpa only [legendreA,Complex.ofReal_neg,neg_sq] using h

end Inflation.Modulation

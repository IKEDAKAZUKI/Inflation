import Inflation.Modulation.LegendreSolution

/-! The normalized solution is real and odd on the entire open interval.
Its bounds at either singular endpoint follow from the same convergent basis. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Modulation
open Set Filter Topology ComplexConjugate

def SecondOrderCurve.oddReflection (f : SecondOrderCurve) : SecondOrderCurve where
  value x := -f.value (-x)
  first x := f.first (-x)
  second x := -f.second (-x)

theorem legendre_reflection_solves (r M : ℝ) (f : SecondOrderCurve)
    (hf : f.Solves legendreA legendreB (legendreC r M) (Ioo (-1) 1)) :
    f.oddReflection.Solves legendreA legendreB (legendreC r M) (Ioo (-1) 1) := by
  intro x hx
  have hn : -x ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.2],by linarith [hx.1]⟩
  have hc := (hasDerivAt_id x).neg
  have h0 := ((hf (-x) hn).1.scomp x hc).neg
  have h1 := (hf (-x) hn).2.1.scomp x hc
  refine ⟨?_,?_,?_⟩
  · simpa only [SecondOrderCurve.oddReflection,Function.comp_def,neg_smul,one_smul,neg_neg] using! h0
  · simpa only [SecondOrderCurve.oddReflection,Function.comp_def,neg_smul,one_smul] using! h1
  · have h := (hf (-x) hn).2.2
    dsimp [SecondOrderCurve.oddReflection,legendreA,legendreB,legendreC] at *
    simp only [Complex.ofReal_neg,neg_sq] at h
    linear_combination -h

theorem normalizedLegendreCurve_odd (r M : ℝ) (hr : r ≠ 0) {x : ℝ}
    (hx : x ∈ Ioo (-1) 1) :
    (normalizedLegendreCurve r M).value (-x)= -(normalizedLegendreCurve r M).value x ∧
    (normalizedLegendreCurve r M).first (-x)=(normalizedLegendreCurve r M).first x := by
  have hW (t : ℝ) (ht : t ∈ Ioo (-1) 1) :
      weightedWronskian legendreA (endpointLegendreCurve r M) (endpointLegendreCurve (-r) M) t ≠ 0 := by
    rw [legendre_basis_wronskian r M t ht]
    exact mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hr)
  have h := second_order_unique_from_basis legendreA legendreB (legendreC r M)
    (endpointLegendreCurve r M) (endpointLegendreCurve (-r) M)
    (normalizedLegendreCurve r M).oddReflection (normalizedLegendreCurve r M)
    (-1) 1 0 (by norm_num) (fun t _ => legendreA_hasDerivAt t)
    (endpointLegendreCurve_solves r M) (oppositeLegendreCurve_solves r M)
    (legendre_reflection_solves r M _ (normalizedLegendreCurve_solves r M))
    (normalizedLegendreCurve_solves r M) hW
    (by simp [SecondOrderCurve.oddReflection])
    (by simp [SecondOrderCurve.oddReflection]) x hx
  change -(normalizedLegendreCurve r M).value (-x)=(normalizedLegendreCurve r M).value x ∧
    (normalizedLegendreCurve r M).first (-x)=(normalizedLegendreCurve r M).first x at h
  exact ⟨by linear_combination -h.1,h.2⟩

theorem realOddLegendre_odd (r M : ℝ) (hr : r ≠ 0) {x : ℝ} (hx : x ∈ Ioo (-1) 1) :
    realOddLegendre r M (-x)= -realOddLegendre r M x := by
  exact congrArg Complex.re (normalizedLegendreCurve_odd r M hr hx).1

theorem realOddLegendre_hasDerivAt (r M : ℝ) {x : ℝ} (hx : x ∈ Ioo (-1) 1) :
    HasDerivAt (realOddLegendre r M) ((normalizedLegendreCurve r M).first x).re x := by
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (normalizedLegendreCurve_solves r M x hx).1
  simpa only [Function.comp_def,Complex.reCLM_apply,realOddLegendre] using! h

theorem realOddLegendre_initial (r M : ℝ) (hr : r ≠ 0) :
    realOddLegendre r M 0=0 ∧ HasDerivAt (realOddLegendre r M) 1 0 := by
  constructor
  · simp [realOddLegendre]
  · have h := realOddLegendre_hasDerivAt r M (x := 0) (by norm_num)
    rw [normalizedLegendreCurve_first_zero r M hr,Complex.one_re] at h
    exact h

theorem endpointFunction_bounded_unit (kappa M : ℝ) :
    ∃ C : ℝ,0<C ∧ ∀ z ∈ Icc (0 : ℝ) 1,‖endpointFunction kappa M z‖≤C := by
  have hc : ContinuousOn (fun z : ℝ => ‖endpointFunction kappa M z‖) (Icc 0 1) := by
    intro z hz
    have hnorm : ‖(z : ℂ)‖<2 := by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hz.1]
      linarith [hz.2]
    exact ((endpointFunction_analyticAt kappa M hnorm).continuousAt.comp
      Complex.continuous_ofReal.continuousAt).norm.continuousWithinAt
  obtain ⟨v,hv,hmax⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).exists_isMaxOn
    ⟨0,by norm_num⟩ hc
  refine ⟨‖endpointFunction kappa M v‖+1,by positivity,?_⟩
  intro z hz
  have h := hmax hz
  change ‖endpointFunction kappa M z‖≤‖endpointFunction kappa M v‖ at h
  linarith

/-- Boundedness at both open singular endpoints, derived from the same odd solution. -/
theorem normalizedLegendreCurve_bounded (r M : ℝ) (hr : r ≠ 0) :
    ∃ C : ℝ,0<C ∧ ∀ x ∈ Ioo (-1 : ℝ) 1,‖(normalizedLegendreCurve r M).value x‖≤C := by
  obtain ⟨Cp,hCp,hp⟩ := endpointFunction_bounded_unit r M
  obtain ⟨Cm,hCm,hm⟩ := endpointFunction_bounded_unit (-r) M
  let C := ‖legendreEndpointCoefficient r M‖*(Cp+Cm)+1
  have hright (x : ℝ) (hx : x ∈ Ioo (-1 : ℝ) 1) (hx0 : 0≤x) :
      ‖(normalizedLegendreCurve r M).value x‖≤C := by
    have hz : 1-x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.2],by linarith⟩
    have hpz := hp (1-x) hz
    have hmz := hm (1-x) hz
    dsimp [normalizedLegendreCurve,SecondOrderCurve.add,SecondOrderCurve.scale,endpointLegendreCurve,endpointMode]
    calc
      _ ≤ ‖legendreEndpointCoefficient r M*(endpointPhase r (1-x)*endpointFunction r M ((1-x : ℝ) : ℂ))‖+
          ‖conj (legendreEndpointCoefficient r M)*(endpointPhase (-r) (1-x)*endpointFunction (-r) M ((1-x : ℝ) : ℂ))‖ := norm_add_le _ _
      _ = ‖legendreEndpointCoefficient r M‖*(‖endpointFunction r M ((1-x : ℝ) : ℂ)‖+‖endpointFunction (-r) M ((1-x : ℝ) : ℂ)‖) := by
        simp only [norm_mul,endpointPhase_norm,one_mul,Complex.norm_conj]
        ring
      _ ≤ C := by dsimp [C];nlinarith [norm_nonneg (legendreEndpointCoefficient r M)]
  refine ⟨C,by dsimp [C];positivity,?_⟩
  intro x hx
  by_cases hx0 : 0≤x
  · exact hright x hx hx0
  · have hn : -x ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.2],by linarith [hx.1]⟩
    have h := hright (-x) hn (by linarith)
    rw [(normalizedLegendreCurve_odd r M hr hx).1,norm_neg] at h
    exact h

end Inflation.Modulation

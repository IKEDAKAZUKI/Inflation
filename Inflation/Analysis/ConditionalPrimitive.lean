import Inflation.Analysis.ImproperIntegralHalfLine
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.CStarAlgebra.Matrix
import Inflation.Symplectic.Omega

namespace Inflation
open Filter Topology Set MeasureTheory
open scoped Matrix.Norms.L2Operator

lemma inverse_square_integrable {X : ℝ} (hX : 0<X) :
    IntegrableOn (fun u : ℝ => 1/u^2) (Ioi X) := by
  simpa [Real.rpow_neg_ofNat] using
    integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ)< -1) hX

lemma inverse_square_integral {X : ℝ} (hX : 0<X) :
    (∫ u in Ioi X,(1/u^2:ℝ))=1/X := by
  have h := integral_Ioi_rpow_of_lt (by norm_num : (-2:ℝ)< -1) hX
  norm_num [Real.rpow_neg_ofNat, Real.rpow_neg_one] at h
  simpa only [one_div] using h

/-- A bounded fast primitive plus an integrable differentiated remainder
constructs a genuinely conditional tail integral. -/
theorem conditional_tail_from_primitive {K Q E : ℝ → Mat4} {X : ℝ}
    (hX : 0<X) (hcK : ContinuousOn K (Ioi 0)) (hcE : ContinuousOn E (Ioi 0))
    (hd : ∀ u>0,HasDerivAt Q (K u+E u) u)
    (htQ : Tendsto Q atTop (𝓝 (0:Mat4))) (hiE : IntegrableOn E (Ioi X)) :
    HasImproperIntegralAtTop K X (-Q X-∫ u in Ioi X,E u) := by
  have hi := intervalIntegral_tendsto_integral_Ioi X hiE tendsto_id
  have ht : Tendsto (fun R => Q R-Q X-∫ u in X..R,E u) atTop
      (𝓝 (-Q X-∫ u in Ioi X,E u)) := by
    simpa only [zero_sub, id_eq] using (htQ.sub_const (Q X)).sub hi
  apply ht.congr'
  filter_upwards [eventually_ge_atTop X] with R hR
  have hpos : uIcc X R ⊆ Ioi 0 := by
    rw [uIcc_of_le hR]
    intro u hu
    exact hX.trans_le hu.1
  have hKi : IntervalIntegrable K volume X R := (hcK.mono hpos).intervalIntegrable
  have hEi : IntervalIntegrable E volume X R := (hcE.mono hpos).intervalIntegrable
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu => hd u (hpos hu)) (hKi.add hEi)
  rw [intervalIntegral.integral_add hKi hEi] at hf
  rw [← hf]
  abel

/-- The canonical tail selector inherits the derived norm estimate. -/
theorem conditional_tail_bound {K Q E : ℝ → Mat4} {X Cq Ce : ℝ}
    (hX : 0<X) (hcK : ContinuousOn K (Ioi 0)) (hcE : ContinuousOn E (Ioi 0))
    (hd : ∀ u>0,HasDerivAt Q (K u+E u) u)
    (htQ : Tendsto Q atTop (𝓝 (0:Mat4))) (hiE : IntegrableOn E (Ioi X))
    (hq : ‖Q X‖ ≤ Cq/X) (he : ∀ u∈Ioi X,‖E u‖ ≤ Ce/u^2) :
    ImproperIntegrableAtTop K X ∧ ‖improperIntegralAtTop K X‖ ≤ (Cq+Ce)/X := by
  have hp := conditional_tail_from_primitive hX hcK hcE hd htQ hiE
  refine ⟨⟨_,hp⟩,?_⟩
  rw [improperIntegralAtTop_eq hp]
  have hdom : IntegrableOn (fun u : ℝ => Ce/u^2) (Ioi X) := by
    change Integrable (fun u : ℝ => Ce/u^2) (volume.restrict (Ioi X))
    convert (inverse_square_integrable hX).const_mul Ce using 1 <;> ext u <;> ring
  have hb : ‖∫ u in Ioi X,E u‖ ≤ Ce/X := by
    calc
      _ ≤ ∫ u in Ioi X,‖E u‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ u in Ioi X,Ce/u^2 := by
        apply integral_mono_ae hiE.norm hdom
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        exact he u hu
      _ = Ce/X := by
        have heq : (fun u : ℝ => Ce/u^2) = (fun u : ℝ => Ce*(1/u^2)) := by
          funext u; ring
        rw [heq, integral_const_mul, inverse_square_integral hX]
        ring
  calc
    _ ≤ ‖-Q X‖+‖∫ u in Ioi X,E u‖ := norm_sub_le _ _
    _ ≤ Cq/X+Ce/X := add_le_add (by simpa only [norm_neg] using hq) hb
    _ = _ := by ring

end Inflation

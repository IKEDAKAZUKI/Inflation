import Inflation.Bosonic.CoherentL2Multiplier
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Normalized weakly countably additive coherent effects on the full plane.
Each effect is a compression of an outcome-space projection. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open MeasureTheory InnerProductSpace Filter Topology
open scoped ENNReal ComplexOrder

lemma outcome_indicator_measurable (B : Set (ℝ × ℝ)) (hB : MeasurableSet B) :
    AEStronglyMeasurable (B.indicator (fun _ => (1:ℂ))) (volume : Measure (ℝ × ℝ)) :=
  aestronglyMeasurable_const.indicator hB

lemma outcome_indicator_bound (B : Set (ℝ × ℝ)) (p : ℝ × ℝ) :
    ‖B.indicator (fun _ => (1:ℂ)) p‖ ≤ 1 := by
  by_cases hp : p ∈ B <;> simp [hp]

def coherentOutcomeProjection (B : Set (ℝ × ℝ)) (hB : MeasurableSet B) :
    CoherentL2 →L[ℂ] CoherentL2 :=
  coherentMultiplier (B.indicator (fun _ => (1:ℂ)))
    (outcome_indicator_measurable B hB) 1 (outcome_indicator_bound B)

lemma coherent_outcome_projection_ae (B : Set (ℝ × ℝ)) (hB : MeasurableSet B)
    (f : CoherentL2) :
    (coherentOutcomeProjection B hB f : ℝ × ℝ → ℂ) =ᵐ[volume] B.indicator (fun p => f p) := by
  filter_upwards [coherent_multiplier_value_ae (B.indicator (fun _ => (1:ℂ)))
    (outcome_indicator_measurable B hB) 1 (outcome_indicator_bound B) f] with p hp
  change coherentMultiplierValue (B.indicator (fun _ => (1:ℂ)))
    (outcome_indicator_measurable B hB) 1 (outcome_indicator_bound B) f p = _
  rw [hp]
  by_cases hb : p ∈ B <;> simp [hb]

lemma coherent_outcome_projection_univ :
    coherentOutcomeProjection Set.univ MeasurableSet.univ = ContinuousLinearMap.id ℂ CoherentL2 := by
  simpa only [coherentOutcomeProjection,Set.indicator_univ] using coherent_multiplier_one

def coherentEffect (B : Set (ℝ × ℝ)) (hB : MeasurableSet B) : FockOperator ℕ :=
  ((coherentOutcomeProjection B hB).comp coherentAnalysis).adjoint.comp
    ((coherentOutcomeProjection B hB).comp coherentAnalysis)

theorem coherent_effect_positive (B : Set (ℝ × ℝ)) (hB : MeasurableSet B) :
    0 ≤ coherentEffect B hB :=
  (ContinuousLinearMap.nonneg_iff_isPositive _).mpr
    (ContinuousLinearMap.isPositive_adjoint_comp_self _)

theorem coherent_effect_univ : coherentEffect Set.univ MeasurableSet.univ = 1 := by
  simp only [coherentEffect,coherent_outcome_projection_univ,ContinuousLinearMap.id_comp]
  exact coherent_analysis_adjoint_identity

theorem coherent_effect_pairing (B : Set (ℝ × ℝ)) (hB : MeasurableSet B)
    (x y : FockSpace ℕ) :
    inner ℂ x (coherentEffect B hB y) =
      ∫ p in B, inner ℂ (coherentAnalysis x p) (coherentAnalysis y p) := by
  simp only [coherentEffect,ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right]
  rw [MeasureTheory.L2.inner_def,← integral_indicator hB]
  apply integral_congr_ae
  filter_upwards [coherent_outcome_projection_ae B hB (coherentAnalysis x),
    coherent_outcome_projection_ae B hB (coherentAnalysis y)] with p hx hy
  rw [hx,hy]
  by_cases hp : p ∈ B <;> simp [hp]

theorem coherent_effect_countably_additive (B : ℕ → Set (ℝ × ℝ))
    (hB : ∀ n, MeasurableSet (B n)) (hd : Pairwise (fun i j => Disjoint (B i) (B j)))
    (x y : FockSpace ℕ) :
    HasSum (fun n => inner ℂ x (coherentEffect (B n) (hB n) y))
      (inner ℂ x (coherentEffect (⋃ n, B n) (MeasurableSet.iUnion hB) y)) := by
  simp_rw [coherent_effect_pairing]
  exact hasSum_integral_iUnion hB hd
    (MeasureTheory.L2.integrable_inner (coherentAnalysis x) (coherentAnalysis y)).integrableOn

theorem coherent_effect_complement (B : Set (ℝ × ℝ)) (hB : MeasurableSet B) :
    coherentEffect B hB + coherentEffect Bᶜ hB.compl = 1 := by
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  simp only [add_apply,inner_add_right,coherent_effect_pairing]
  rw [integral_add_compl hB (MeasureTheory.L2.integrable_inner (coherentAnalysis x) (coherentAnalysis y)),
    ← MeasureTheory.L2.inner_def]
  exact coherentAnalysisIsometry.inner_map_map x y

theorem coherent_effect_le_one (B : Set (ℝ × ℝ)) (hB : MeasurableSet B) :
    coherentEffect B hB ≤ 1 := by
  have hp := coherent_effect_positive Bᶜ hB.compl
  have hc := coherent_effect_complement B hB
  have he : coherentEffect Bᶜ hB.compl = 1 - coherentEffect B hB := by
    rw [← hc]
    abel
  rw [he] at hp
  exact sub_nonneg.mp hp

end Inflation.Bosonic

import Inflation.Bosonic.CoherentEffects

/-! Bounded scalar multipliers on real-line L2, with arbitrary Hilbert fibres.
Measurable set multipliers are genuine orthogonal projections. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open MeasureTheory InnerProductSpace Filter Topology
open scoped ENNReal ComplexOrder

abbrev RealL2 (E : Type*) [NormedAddCommGroup E] := Lp E 2 (volume : Measure ℝ)

section Multipliers
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

lemma real_multiplier_memLp (m : ℝ → ℂ)
    (hm : AEStronglyMeasurable m (volume : Measure ℝ))
    (K : ℝ) (hK : ∀ q, ‖m q‖ ≤ K) (f : RealL2 E) :
    MemLp (fun q => m q • f q) 2 (volume : Measure ℝ) := by
  apply (Lp.memLp f).of_le_mul (c := K) (hm.smul (Lp.aestronglyMeasurable f))
  filter_upwards [] with q
  change ‖m q • f q‖ ≤ K*‖f q‖
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (hK q) (norm_nonneg _)

def realMultiplierValue (m : ℝ → ℂ)
    (hm : AEStronglyMeasurable m (volume : Measure ℝ))
    (K : ℝ) (hK : ∀ q, ‖m q‖ ≤ K) (f : RealL2 E) : RealL2 E :=
  (real_multiplier_memLp m hm K hK f).toLp (fun q => m q • f q)

lemma real_multiplier_value_ae (m : ℝ → ℂ)
    (hm : AEStronglyMeasurable m (volume : Measure ℝ))
    (K : ℝ) (hK : ∀ q, ‖m q‖ ≤ K) (f : RealL2 E) :
    (realMultiplierValue m hm K hK f : ℝ → E) =ᵐ[volume] fun q => m q • f q :=
  (real_multiplier_memLp m hm K hK f).coeFn_toLp

lemma real_multiplier_value_add (m : ℝ → ℂ)
    (hm : AEStronglyMeasurable m (volume : Measure ℝ))
    (K : ℝ) (hK : ∀ q, ‖m q‖ ≤ K) (f g : RealL2 E) :
    realMultiplierValue m hm K hK (f+g) =
      realMultiplierValue m hm K hK f + realMultiplierValue m hm K hK g := by
  apply Lp.ext
  filter_upwards [real_multiplier_value_ae m hm K hK (f+g),
    real_multiplier_value_ae m hm K hK f,real_multiplier_value_ae m hm K hK g,
    Lp.coeFn_add f g,Lp.coeFn_add (realMultiplierValue m hm K hK f)
      (realMultiplierValue m hm K hK g)] with q hfg hf hg hsum hout
  simp only [Pi.add_apply] at hsum hout
  rw [hfg,hout,hf,hg,hsum,smul_add]

lemma real_multiplier_value_smul (m : ℝ → ℂ)
    (hm : AEStronglyMeasurable m (volume : Measure ℝ))
    (K : ℝ) (hK : ∀ q, ‖m q‖ ≤ K) (c : ℂ) (f : RealL2 E) :
    realMultiplierValue m hm K hK (c • f)=c • realMultiplierValue m hm K hK f := by
  apply Lp.ext
  filter_upwards [real_multiplier_value_ae m hm K hK (c • f),
    real_multiplier_value_ae m hm K hK f,Lp.coeFn_smul c f,
    Lp.coeFn_smul c (realMultiplierValue m hm K hK f)] with q hc hf hs ho
  simp only [Pi.smul_apply] at hs ho
  rw [hc,ho,hf,hs,smul_comm]

lemma real_multiplier_value_norm (m : ℝ → ℂ)
    (hm : AEStronglyMeasurable m (volume : Measure ℝ))
    (K : ℝ) (hK : ∀ q, ‖m q‖ ≤ K) (f : RealL2 E) :
    ‖realMultiplierValue m hm K hK f‖ ≤ K*‖f‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [real_multiplier_value_ae m hm K hK f] with q hq
  rw [hq,norm_smul]
  exact mul_le_mul_of_nonneg_right (hK q) (norm_nonneg _)

def realMultiplier (m : ℝ → ℂ)
    (hm : AEStronglyMeasurable m (volume : Measure ℝ))
    (K : ℝ) (hK : ∀ q, ‖m q‖ ≤ K) : RealL2 E →L[ℂ] RealL2 E :=
  ({toFun := realMultiplierValue m hm K hK
    map_add' := real_multiplier_value_add m hm K hK
    map_smul' := real_multiplier_value_smul m hm K hK} :
      RealL2 E →ₗ[ℂ] RealL2 E).mkContinuous K (real_multiplier_value_norm m hm K hK)

lemma real_multiplier_ae (m : ℝ → ℂ)
    (hm : AEStronglyMeasurable m (volume : Measure ℝ))
    (K : ℝ) (hK : ∀ q, ‖m q‖ ≤ K) (f : RealL2 E) :
    (realMultiplier m hm K hK f : ℝ → E) =ᵐ[volume] fun q => m q • f q :=
  real_multiplier_value_ae m hm K hK f

theorem real_multiplier_one :
    realMultiplier (E:=E) (fun _ => (1:ℂ)) aestronglyMeasurable_const 1 (by simp) =
      ContinuousLinearMap.id ℂ (RealL2 E) := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [real_multiplier_ae (fun _ => (1:ℂ))
    aestronglyMeasurable_const 1 (by simp) f] with q hq
  simpa using hq

lemma real_indicator_measurable (B : Set ℝ) (hB : MeasurableSet B) :
    AEStronglyMeasurable (B.indicator (fun _ => (1:ℂ))) (volume : Measure ℝ) :=
  aestronglyMeasurable_const.indicator hB

lemma real_indicator_bound (B : Set ℝ) (q : ℝ) :
    ‖B.indicator (fun _ => (1:ℂ)) q‖ ≤ 1 := by
  by_cases hq : q ∈ B <;> simp [hq]

def realL2Projection (B : Set ℝ) (hB : MeasurableSet B) : RealL2 E →L[ℂ] RealL2 E :=
  realMultiplier (B.indicator (fun _ => (1:ℂ))) (real_indicator_measurable B hB)
    1 (real_indicator_bound B)

lemma real_projection_ae (B : Set ℝ) (hB : MeasurableSet B) (f : RealL2 E) :
    (realL2Projection B hB f : ℝ → E) =ᵐ[volume] B.indicator (fun q => f q) := by
  filter_upwards [real_multiplier_ae (B.indicator (fun _ => (1:ℂ)))
    (real_indicator_measurable B hB) 1 (real_indicator_bound B) f] with q hq
  change realMultiplier _ _ _ _ f q = _
  rw [hq]
  by_cases hb : q ∈ B <;> simp [hb]

@[simp] theorem real_projection_univ :
    realL2Projection (E:=E) Set.univ MeasurableSet.univ = ContinuousLinearMap.id ℂ (RealL2 E) := by
  simpa only [realL2Projection,Set.indicator_univ] using (real_multiplier_one (E:=E))

/-- Projection multiplication is the intersection law on the actual L2 space. -/
theorem real_projection_comp (B C : Set ℝ) (hB : MeasurableSet B) (hC : MeasurableSet C) :
    (realL2Projection (E:=E) B hB).comp (realL2Projection C hC) =
      realL2Projection (B ∩ C) (hB.inter hC) := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [real_projection_ae B hB (realL2Projection C hC f),
    real_projection_ae C hC f,real_projection_ae (B ∩ C) (hB.inter hC) f] with q h1 h2 h3
  change realL2Projection B hB (realL2Projection C hC f) q=realL2Projection (B ∩ C) _ f q
  rw [h1,h3]
  by_cases hb : q ∈ B <;> by_cases hc : q ∈ C <;> simp [hb,hc,h2]

@[simp] theorem real_projection_idempotent (B : Set ℝ) (hB : MeasurableSet B) :
    (realL2Projection (E:=E) B hB).comp (realL2Projection B hB)=realL2Projection B hB := by
  simpa only [Set.inter_self] using real_projection_comp (E:=E) B B hB hB

end Multipliers

section Hilbert
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [completeE : CompleteSpace E]

omit completeE in
lemma real_multiplier_pairing [_completeE : CompleteSpace E] (m : ℝ → ℂ)
    (hm : AEStronglyMeasurable m (volume : Measure ℝ))
    (K : ℝ) (hK : ∀ q, ‖m q‖ ≤ K) (f g : RealL2 E) :
    inner ℂ f (realMultiplier m hm K hK g) = ∫ q : ℝ, m q * inner ℂ (f q) (g q) := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [real_multiplier_ae m hm K hK g] with q hq
  rw [hq,inner_smul_right]

lemma real_projection_pairing (B : Set ℝ) (hB : MeasurableSet B) (f g : RealL2 E) :
    inner ℂ f (realL2Projection B hB g) = ∫ q in B, inner ℂ (f q) (g q) := by
  rw [realL2Projection,real_multiplier_pairing,← integral_indicator hB]
  apply integral_congr_ae
  filter_upwards [] with q
  by_cases hq : q ∈ B <;> simp [hq]

theorem real_projection_adjoint (B : Set ℝ) (hB : MeasurableSet B) :
    (realL2Projection (E:=E) B hB).adjoint=realL2Projection B hB := by
  apply ContinuousLinearMap.ext
  intro g
  apply ext_inner_left ℂ
  intro f
  rw [ContinuousLinearMap.adjoint_inner_right,MeasureTheory.L2.inner_def,real_projection_pairing,
    ← integral_indicator hB]
  apply integral_congr_ae
  filter_upwards [real_projection_ae B hB f] with q hq
  rw [hq]
  by_cases hb : q ∈ B <;> simp [hb]

end Hilbert
end Inflation.Bosonic

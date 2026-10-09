import Inflation.Bosonic.CoherentAnalysis

/-! Bounded outcome functions act as genuine L2 multipliers. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open MeasureTheory InnerProductSpace Filter Topology
open scoped ENNReal

lemma coherent_multiplier_memLp (m : ℝ × ℝ → ℂ)
    (hm : AEStronglyMeasurable m (volume : Measure (ℝ × ℝ)))
    (K : ℝ) (hK : ∀ p, ‖m p‖ ≤ K) (f : CoherentL2) :
    MemLp (fun p => m p*f p) 2 (volume : Measure (ℝ × ℝ)) := by
  apply (Lp.memLp f).of_le_mul (c := K) (hm.mul (Lp.aestronglyMeasurable f))
  filter_upwards [] with p
  change ‖m p*f p‖ ≤ K*‖f p‖
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hK p) (norm_nonneg _)

def coherentMultiplierValue (m : ℝ × ℝ → ℂ)
    (hm : AEStronglyMeasurable m (volume : Measure (ℝ × ℝ)))
    (K : ℝ) (hK : ∀ p, ‖m p‖ ≤ K) (f : CoherentL2) : CoherentL2 :=
  (coherent_multiplier_memLp m hm K hK f).toLp (fun p => m p*f p)

lemma coherent_multiplier_value_ae (m : ℝ × ℝ → ℂ)
    (hm : AEStronglyMeasurable m (volume : Measure (ℝ × ℝ)))
    (K : ℝ) (hK : ∀ p, ‖m p‖ ≤ K) (f : CoherentL2) :
    (coherentMultiplierValue m hm K hK f : ℝ × ℝ → ℂ) =ᵐ[volume] fun p => m p*f p :=
  (coherent_multiplier_memLp m hm K hK f).coeFn_toLp

lemma coherent_multiplier_value_add (m : ℝ × ℝ → ℂ)
    (hm : AEStronglyMeasurable m (volume : Measure (ℝ × ℝ)))
    (K : ℝ) (hK : ∀ p, ‖m p‖ ≤ K) (f g : CoherentL2) :
    coherentMultiplierValue m hm K hK (f+g) =
      coherentMultiplierValue m hm K hK f + coherentMultiplierValue m hm K hK g := by
  apply Lp.ext
  filter_upwards [coherent_multiplier_value_ae m hm K hK (f+g),
    coherent_multiplier_value_ae m hm K hK f,coherent_multiplier_value_ae m hm K hK g,
    Lp.coeFn_add f g,Lp.coeFn_add (coherentMultiplierValue m hm K hK f)
      (coherentMultiplierValue m hm K hK g)] with p hfg hf hg hsum hout
  simp only [Pi.add_apply] at hsum hout
  rw [hfg,hout,hf,hg,hsum,mul_add]

lemma coherent_multiplier_value_smul (m : ℝ × ℝ → ℂ)
    (hm : AEStronglyMeasurable m (volume : Measure (ℝ × ℝ)))
    (K : ℝ) (hK : ∀ p, ‖m p‖ ≤ K) (c : ℂ) (f : CoherentL2) :
    coherentMultiplierValue m hm K hK (c • f) = c • coherentMultiplierValue m hm K hK f := by
  apply Lp.ext
  filter_upwards [coherent_multiplier_value_ae m hm K hK (c • f),
    coherent_multiplier_value_ae m hm K hK f,Lp.coeFn_smul c f,
    Lp.coeFn_smul c (coherentMultiplierValue m hm K hK f)] with p hc hf hs ho
  simp only [Pi.smul_apply,smul_eq_mul] at hs ho
  rw [hc,ho,hf,hs]
  ring

lemma coherent_multiplier_value_norm (m : ℝ × ℝ → ℂ)
    (hm : AEStronglyMeasurable m (volume : Measure (ℝ × ℝ)))
    (K : ℝ) (hK : ∀ p, ‖m p‖ ≤ K) (f : CoherentL2) :
    ‖coherentMultiplierValue m hm K hK f‖ ≤ K*‖f‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [coherent_multiplier_value_ae m hm K hK f] with p hp
  rw [hp,norm_mul]
  exact mul_le_mul_of_nonneg_right (hK p) (norm_nonneg _)

def coherentMultiplier (m : ℝ × ℝ → ℂ)
    (hm : AEStronglyMeasurable m (volume : Measure (ℝ × ℝ)))
    (K : ℝ) (hK : ∀ p, ‖m p‖ ≤ K) : CoherentL2 →L[ℂ] CoherentL2 :=
  ({toFun := coherentMultiplierValue m hm K hK
    map_add' := coherent_multiplier_value_add m hm K hK
    map_smul' := coherent_multiplier_value_smul m hm K hK} :
      CoherentL2 →ₗ[ℂ] CoherentL2).mkContinuous K (coherent_multiplier_value_norm m hm K hK)

@[simp] lemma coherent_multiplier_apply (m : ℝ × ℝ → ℂ)
    (hm : AEStronglyMeasurable m (volume : Measure (ℝ × ℝ)))
    (K : ℝ) (hK : ∀ p, ‖m p‖ ≤ K) (f : CoherentL2) :
    coherentMultiplier m hm K hK f = coherentMultiplierValue m hm K hK f := rfl

theorem coherent_multiplier_one :
    coherentMultiplier (fun _ => (1:ℂ)) aestronglyMeasurable_const 1 (by simp) =
      ContinuousLinearMap.id ℂ CoherentL2 := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [coherent_multiplier_value_ae (fun _ => (1:ℂ))
    aestronglyMeasurable_const 1 (by simp) f] with p hp
  simpa using hp

def coherentWeakIntegral (m : ℝ × ℝ → ℂ)
    (hm : AEStronglyMeasurable m (volume : Measure (ℝ × ℝ)))
    (K : ℝ) (hK : ∀ p, ‖m p‖ ≤ K) : FockOperator ℕ :=
  coherentAnalysis.adjoint.comp ((coherentMultiplier m hm K hK).comp coherentAnalysis)

theorem coherent_weak_integral_one :
    coherentWeakIntegral (fun _ => (1:ℂ)) aestronglyMeasurable_const 1 (by simp) = 1 := by
  simp only [coherentWeakIntegral,coherent_multiplier_one,ContinuousLinearMap.id_comp]
  exact coherent_analysis_adjoint_identity

end Inflation.Bosonic

import Inflation.Bosonic.PositionOutcomeWeights

/-! The actual sharp channel output is the normalized state-weighted integral
for every complex input, with the same sharp PVM outcome density. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open MeasureTheory InnerProductSpace Filter Topology FockTraceClass
open scoped ENNReal ComplexOrder

section PreparationIntegral
variable (out : ℝ → FockSpace ℕ) (hout : Continuous out) (hn : ∀ q, ‖out q‖=1)
include hout hn

lemma pure_preparation_integrable (w : RealL1 ℂ) :
    Integrable (fun q : ℝ => w q • rankOneOp (out q) (out q)) := by
  have hc := trace_dyad_continuous.comp (hout.prodMk hout)
  apply (L1.integrable_coeFn w).norm.mono'
    ((Lp.aestronglyMeasurable w).smul hc.aestronglyMeasurable)
  filter_upwards [] with q
  change ‖w q • rankOneOp (out q) (out q)‖ ≤ ‖w q‖
  simp only [norm_smul,rankOneOp_norm,hn,mul_one,le_refl]

def purePreparationIntegral : RealL1 ℂ →L[ℂ] FockTraceClass ℕ :=
  ({toFun := fun w => ∫ q : ℝ, w q • rankOneOp (out q) (out q)
    map_add' := by
      intro f g
      calc
        _ = ∫ q : ℝ, f q • rankOneOp (out q) (out q) + g q • rankOneOp (out q) (out q) := by
          apply integral_congr_ae
          filter_upwards [Lp.coeFn_add f g] with q hq
          simp only [Pi.add_apply] at hq
          rw [hq,add_smul]
        _ = _ := integral_add (pure_preparation_integrable out hout hn f)
          (pure_preparation_integrable out hout hn g)
    map_smul' := by
      intro c f
      calc
        _ = ∫ q : ℝ, c • (f q • rankOneOp (out q) (out q)) := by
          apply integral_congr_ae
          filter_upwards [Lp.coeFn_smul c f] with q hq
          simp only [Pi.smul_apply,smul_eq_mul] at hq
          rw [hq,smul_smul]
        _ = _ := integral_smul c _} : RealL1 ℂ →ₗ[ℂ] FockTraceClass ℕ).mkContinuous 1 (by
          intro f
          change ‖∫ q : ℝ, f q • rankOneOp (out q) (out q)‖ ≤ 1*‖f‖
          rw [one_mul,L1.norm_eq_integral_norm]
          have h := norm_integral_le_integral_norm (μ:=(volume : Measure ℝ)) (fun q : ℝ => f q • rankOneOp (out q) (out q))
          simpa only [norm_smul,rankOneOp_norm,hn,mul_one] using h)

/-- The independently constructed sharp channel and the same PVM weight integral coincide. -/
theorem sharp_local_state_weighted_identity :
    sharpLocalMap out hout hn=(purePreparationIntegral out hout hn).comp positionOutcomeDensity := by
  apply trace_map_ext_matrix_units
  intro i j
  rw [sharp_local_dyad]
  change (∫ q : ℝ, positionDyadWeight (ket i) (ket j) q • rankOneOp (out q) (out q)) =
    ∫ q : ℝ, positionOutcomeDensity (rankOneOp (ket i) (ket j)) q • rankOneOp (out q) (out q)
  apply integral_congr_ae
  filter_upwards [position_outcome_dyad_ae (ket i) (ket j)] with q hq
  rw [hq]

theorem sharp_state_weighted_integral (T : FockTraceClass ℕ) :
    Integrable (fun q : ℝ => positionOutcomeDensity T q • rankOneOp (out q) (out q)) ∧
      (sharpMeasurePrepare out hout hn).map T=
        ∫ q : ℝ, positionOutcomeDensity T q • rankOneOp (out q) (out q) := by
  refine ⟨pure_preparation_integrable out hout hn _,?_⟩
  change sharpLocalMap out hout hn T=_
  rw [sharp_local_state_weighted_identity]
  rfl

end PreparationIntegral

/-- Physical processing keeps the same outcome density and actual prepared states. -/
theorem processed_sharp_integral (pre post : FockChannel ℕ ℕ)
    (out : ℝ → FockSpace ℕ) (hout : Continuous out) (hn : ∀ q, ‖out q‖=1)
    (T : FockTraceClass ℕ) :
    Integrable (fun q : ℝ => positionOutcomeDensity (pre.map T) q • post.map (rankOneOp (out q) (out q))) ∧
      (post.comp ((sharpMeasurePrepare out hout hn).comp pre)).map T =
        ∫ q : ℝ, positionOutcomeDensity (pre.map T) q • post.map (rankOneOp (out q) (out q)) := by
  have h := sharp_state_weighted_integral out hout hn (pre.map T)
  have hi := post.map.integrable_comp h.1
  simp only [map_smul] at hi
  refine ⟨hi,?_⟩
  change post.map ((sharpMeasurePrepare out hout hn).map (pre.map T))=_
  rw [h.2,← post.map.integral_comp_comm h.1]
  simp only [map_smul]

/-- The same reference extension remains an actual integrable output under physical processing. -/
theorem processed_sharp_reference_integral (pre post : FockChannel ℕ ℕ)
    (out : ℝ → FockSpace ℕ) (hout : Continuous out) (hn : ∀ q, ‖out q‖=1)
    (κ : Type) (T : FockTraceClass (ℕ × κ)) :
    let J := preparedSpectralIsometry (positionReferenceIsometry (κ:=κ)) out hout hn
    Integrable (fun q : ℝ => post.tensor κ (spectralReduction J (pre.tensor κ T) q)) ∧
      (post.comp ((sharpMeasurePrepare out hout hn).comp pre)).tensor κ T =
        ∫ q : ℝ, post.tensor κ (spectralReduction J (pre.tensor κ T) q) := by
  dsimp only
  have h := sharp_reference_output_integral out hout hn κ (pre.tensor κ T)
  refine ⟨(post.tensor κ).integrable_comp h.1,?_⟩
  change post.tensor κ ((sharpMeasurePrepare out hout hn).tensor κ (pre.tensor κ T)) = _
  rw [h.2]
  exact ((post.tensor κ).integral_comp_comm h.1).symm

end Inflation.Bosonic

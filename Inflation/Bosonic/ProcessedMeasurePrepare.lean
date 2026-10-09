import Inflation.Bosonic.CoherentWeights

/-! Actual state-weighted output integrals survive physical preprocessing
and postprocessing. No normalized measurement or output state is postulated. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open MeasureTheory InnerProductSpace Filter Topology FockTraceClass
open scoped ENNReal ComplexOrder

def processedCoherentWeight (pre : FockChannel ℕ ℕ) (p : ℝ × ℝ) :
    FockTraceClass ℕ →L[ℂ] ℂ := (coherentOutcomeWeight p).comp pre.map

def processedCoherentPreparation (post : FockChannel ℕ ℕ)
    (out : ℝ × ℝ → FockSpace ℕ) (p : ℝ × ℝ) : FockTraceClass ℕ :=
  post.map (rankOneOp (out p) (out p))

/-- Every prepared outcome is an actual positive trace-one operator. -/
theorem processed_preparation_density (post : FockChannel ℕ ℕ)
    (out : ℝ × ℝ → FockSpace ℕ) (hn : ∀ p, ‖out p‖=1) (p : ℝ × ℝ) :
    IsDensity (processedCoherentPreparation post out p) := by
  apply post.map_density
  exact ⟨rank_one_nonneg _, by simp [rankOneOp_trace, hn]⟩

/-- These are the original measurement weights after the actual input channel. -/
theorem processed_weight_normalization (pre : FockChannel ℕ ℕ) (T : FockTraceClass ℕ) :
    Integrable (fun p : ℝ × ℝ => processedCoherentWeight pre p T) ∧
      (∫ p : ℝ × ℝ, processedCoherentWeight pre p T)=trace T := by
  refine ⟨coherent_weight_integrable (pre.map T), ?_⟩
  change (∫ p : ℝ × ℝ, coherentOutcomeWeight p (pre.map T))=trace T
  rw [coherent_weight_integral,pre.trace_preserving]

theorem processed_weight_positive (pre : FockChannel ℕ ℕ) (p : ℝ × ℝ)
    (T : FockTraceClass ℕ) (hT : 0 ≤ T.val) :
    0 ≤ processedCoherentWeight pre p T :=
  coherent_weight_positive p (pre.map T) (pre.positive T hT)

/-- Trace-norm integrability is retained before the actual postprocessing
operator is exchanged with the integral. All complex inputs are included. -/
theorem processed_coherent_output_integral (pre post : FockChannel ℕ ℕ)
    (out : ℝ × ℝ → FockSpace ℕ) (hout : Continuous out) (hn : ∀ p, ‖out p‖=1)
    (T : FockTraceClass ℕ) :
    Integrable (fun p : ℝ × ℝ => processedCoherentWeight pre p T •
      processedCoherentPreparation post out p) ∧
      (post.comp ((coherentMeasurePrepare out hout hn).comp pre)).map T =
        ∫ p : ℝ × ℝ, processedCoherentWeight pre p T •
          processedCoherentPreparation post out p := by
  have h := coherent_state_weighted_output out hout hn (pre.map T)
  have hi := post.map.integrable_comp h.1
  simp only [map_smul] at hi
  refine ⟨hi, ?_⟩
  change post.map ((coherentMeasurePrepare out hout hn).map (pre.map T)) = _
  rw [h.2, ← post.map.integral_comp_comm h.1]
  simp only [map_smul, processedCoherentWeight, ContinuousLinearMap.comp_apply,
    processedCoherentPreparation]

/-- The same original Kraus operators define every reference output integral. -/
theorem processed_coherent_reference_integral (pre post : FockChannel ℕ ℕ)
    (out : ℝ × ℝ → FockSpace ℕ) (hout : Continuous out) (hn : ∀ p, ‖out p‖=1)
    (κ : Type) (T : FockTraceClass (ℕ × κ)) :
    let A := amplifiedPlaneFrame (coherentPlaneFrame out hout hn) κ
    Integrable (fun p : ℝ × ℝ => post.tensor κ (planeFrameTerm A p (pre.tensor κ T))) ∧
      (post.comp ((coherentMeasurePrepare out hout hn).comp pre)).tensor κ T =
        ∫ p : ℝ × ℝ, post.tensor κ (planeFrameTerm A p (pre.tensor κ T)) := by
  dsimp only
  have h := (plane_frame_integrable_bound
    (amplifiedPlaneFrame (coherentPlaneFrame out hout hn) κ) (pre.tensor κ T)).1
  refine ⟨(post.tensor κ).integrable_comp h, ?_⟩
  change post.tensor κ (∫ p : ℝ × ℝ,
    planeFrameTerm (amplifiedPlaneFrame (coherentPlaneFrame out hout hn) κ) p
      (pre.tensor κ T)) = _
  exact ((post.tensor κ).integral_comp_comm h).symm

/-- Actual closed separability is preserved by both physical processing maps. -/
theorem processed_coherent_entanglement_breaking (pre post : FockChannel ℕ ℕ)
    (out : ℝ × ℝ → FockSpace ℕ) (hout : Continuous out) (hn : ∀ p, ‖out p‖=1) :
    (post.comp ((coherentMeasurePrepare out hout hn).comp pre)).IsEntanglementBreaking :=
  FockChannel.eb_postprocessing _ _
    (FockChannel.eb_preprocessing _ _ (coherent_measure_prepare_entanglement_breaking out hout hn))

end Inflation.Bosonic

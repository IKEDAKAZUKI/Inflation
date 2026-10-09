import Inflation.Bosonic.SpectralReduction

/-! Actual positive trace-preserving maps obtained by integrating the
constructed L1 outcome density. Positivity is derived on every positive input. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open MeasureTheory InnerProductSpace Filter Topology FockTraceClass
open scoped ENNReal ComplexOrder

theorem positive_map_of_rank_one {ι κ : Type*}
    (C : FockTraceClass ι →L[ℂ] FockTraceClass κ)
    (hC : ∀ x : FockSpace ι, 0 ≤ (C (rankOneOp x x)).val)
    (T : FockTraceClass ι) (hT : 0 ≤ T.val) : 0 ≤ (C T).val := by
  have hs := toOperator.hasSum (C.hasSum (positive_rank_one_hasSum T hT))
  apply (isClosed_le continuous_const continuous_id).mem_of_tendsto hs
  apply Filter.Eventually.of_forall
  intro s
  exact Finset.sum_nonneg (fun i hi => hC _)

section TraceMap
variable {ι κ : Type*} (J : FockSpace ι →ₗᵢ[ℂ] RealL2 (FockSpace κ))

def spectralTraceMap : FockTraceClass ι →L[ℂ] FockTraceClass κ :=
  (realSetIntegral Set.univ).comp (spectralReduction J)

lemma spectral_trace_map_dyad (x y : FockSpace ι) :
    spectralTraceMap J (rankOneOp x y)=∫ q : ℝ, rankOneOp (J x q) (J y q) := by
  simp only [spectralTraceMap,ContinuousLinearMap.comp_apply,spectral_reduction_dyad,
    real_set_integral_apply,Measure.restrict_univ]
  exact integral_congr_ae (real_L2_dyad_ae (J x) (J y))

theorem spectral_trace_map_positive (T : FockTraceClass ι) (hT : 0 ≤ T.val) :
    0 ≤ (spectralTraceMap J T).val := by
  apply positive_map_of_rank_one (spectralTraceMap J) _ T hT
  intro x
  rw [spectral_trace_map_dyad]
  change 0 ≤ toOperator (∫ q : ℝ, rankOneOp (J x q) (J x q))
  rw [← toOperator.integral_comp_comm (real_L2_dyad_integrable (J x) (J x))]
  exact integral_nonneg (fun q => rank_one_nonneg _)

theorem spectral_trace_map_trace (T : FockTraceClass ι) : trace (spectralTraceMap J T)=trace T :=
  spectral_reduction_trace J T

/-- The actual outcome density is trace-norm integrable before its integral is used. -/
theorem spectral_trace_map_integral (T : FockTraceClass ι) :
    Integrable (fun q : ℝ => spectralReduction J T q) ∧
      spectralTraceMap J T=∫ q : ℝ, spectralReduction J T q :=
  ⟨L1.integrable_coeFn _,by simp only [spectralTraceMap,ContinuousLinearMap.comp_apply,
    real_set_integral_apply,Measure.restrict_univ]⟩

end TraceMap
end Inflation.Bosonic

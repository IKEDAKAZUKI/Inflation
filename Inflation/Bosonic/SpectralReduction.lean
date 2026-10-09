import Inflation.Bosonic.RealL2Dyads

/-! A Hilbert-space isometry into real-line L2 defines a trace-class-valued
L1 density. Nuclear representation independence follows from bounded set
pairings, before linearity and the output map are asserted. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open MeasureTheory InnerProductSpace Filter Topology FockTraceClass
open scoped ENNReal ComplexOrder

structure ActualNuclearSeries {ι : Type*} (T : FockTraceClass ι) where
  left : ι → FockSpace ι
  right : ι → FockSpace ι
  summable_norm : Summable (fun i => ‖left i‖*‖right i‖)
  norm_budget : (∑' i, ‖left i‖*‖right i‖) ≤ ‖T‖
  hasSum : HasSum (fun i => rankOneOp (left i) (right i)) T

def actualNuclearSeries {ι : Type*} (T : FockTraceClass ι) : ActualNuclearSeries T := Classical.choice (by
  obtain ⟨u,v,hs,hb,ht⟩ := fock_trace_class_nuclear_series T
  exact ⟨⟨u,v,hs,hb,ht⟩⟩)

section Reduction
variable {ι κ : Type*}
variable (J : FockSpace ι →ₗᵢ[ℂ] RealL2 (FockSpace κ))

def spectralOutcomeObservable (B : Set ℝ) (hB : MeasurableSet B) (A : FockOperator κ) : FockOperator ι :=
  J.toContinuousLinearMap.adjoint.comp
    ((realL2Projection B hB).comp ((A.compLpL 2 volume).comp J.toContinuousLinearMap))

lemma spectral_dyad_set_pairing (x y : FockSpace ι) (B : Set ℝ) (hB : MeasurableSet B)
    (A : FockOperator κ) :
    boundedPairing A (realSetIntegral B (realL2Dyad (J x) (J y))) =
      boundedPairing (spectralOutcomeObservable J B hB A) (rankOneOp x y) := by
  rw [real_L2_dyad_pairing (J x) (J y) B hB A,trace_pairing_rank_one_image]
  simp only [spectralOutcomeObservable,ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right]
  rfl

lemma spectral_nuclear_summable_norm (T : FockTraceClass ι) :
    Summable (fun i => ‖realL2Dyad (J ((actualNuclearSeries T).left i))
      (J ((actualNuclearSeries T).right i))‖) := by
  apply (actualNuclearSeries T).summable_norm.of_nonneg_of_le (fun i => norm_nonneg _)
  intro i
  simpa only [J.norm_map] using real_L2_dyad_norm (J ((actualNuclearSeries T).left i))
    (J ((actualNuclearSeries T).right i))

lemma spectral_nuclear_summable (T : FockTraceClass ι) :
    Summable (fun i => realL2Dyad (J ((actualNuclearSeries T).left i))
      (J ((actualNuclearSeries T).right i))) :=
  Summable.of_norm (spectral_nuclear_summable_norm J T)

def spectralReductionValue (T : FockTraceClass ι) : RealL1 (FockTraceClass κ) :=
  ∑' i, realL2Dyad (J ((actualNuclearSeries T).left i)) (J ((actualNuclearSeries T).right i))

theorem spectral_reduction_value_norm (T : FockTraceClass ι) :
    ‖spectralReductionValue J T‖ ≤ ‖T‖ := by
  calc
    _ ≤ ∑' i, ‖realL2Dyad (J ((actualNuclearSeries T).left i))
        (J ((actualNuclearSeries T).right i))‖ := norm_tsum_le_tsum_norm (spectral_nuclear_summable_norm J T)
    _ ≤ ∑' i, ‖(actualNuclearSeries T).left i‖*‖(actualNuclearSeries T).right i‖ :=
      (spectral_nuclear_summable_norm J T).tsum_le_tsum
        (fun i => by
          simpa only [J.norm_map] using (real_L2_dyad_norm (J ((actualNuclearSeries T).left i)) (J ((actualNuclearSeries T).right i))))
        (actualNuclearSeries T).summable_norm
    _ ≤ _ := (actualNuclearSeries T).norm_budget

/-- The state-weighted density is characterized independently of the chosen nuclear series. -/
theorem spectral_reduction_value_pairing (T : FockTraceClass ι)
    (B : Set ℝ) (hB : MeasurableSet B) (A : FockOperator κ) :
    boundedPairing A (realSetIntegral B (spectralReductionValue J T)) =
      boundedPairing (spectralOutcomeObservable J B hB A) T := by
  have hL := ((boundedPairing A).comp (realSetIntegral B)).hasSum
    (spectral_nuclear_summable J T).hasSum
  have hR := (boundedPairing (spectralOutcomeObservable J B hB A)).hasSum
    (actualNuclearSeries T).hasSum
  simp only [ContinuousLinearMap.comp_apply,spectral_dyad_set_pairing J _ _ B hB A] at hL
  exact hL.unique hR

lemma spectral_reduction_value_add (T S : FockTraceClass ι) :
    spectralReductionValue J (T+S)=spectralReductionValue J T+spectralReductionValue J S := by
  apply real_trace_L1_ext
  intro B hB A
  simp only [map_add,spectral_reduction_value_pairing J _ B hB A]

lemma spectral_reduction_value_smul (z : ℂ) (T : FockTraceClass ι) :
    spectralReductionValue J (z • T)=z • spectralReductionValue J T := by
  apply real_trace_L1_ext
  intro B hB A
  simp only [map_smul,spectral_reduction_value_pairing J _ B hB A]

/-- A constructed contraction on every complex trace-class input. -/
def spectralReduction : FockTraceClass ι →L[ℂ] RealL1 (FockTraceClass κ) :=
  ({toFun := spectralReductionValue J
    map_add' := spectral_reduction_value_add J
    map_smul' := spectral_reduction_value_smul J} :
      FockTraceClass ι →ₗ[ℂ] RealL1 (FockTraceClass κ)).mkContinuous 1
        (fun T => by
          change ‖spectralReductionValue J T‖ ≤ 1*‖T‖
          simpa only [one_mul] using spectral_reduction_value_norm J T)

@[simp] theorem spectral_reduction_dyad (x y : FockSpace ι) :
    spectralReduction J (rankOneOp x y)=realL2Dyad (J x) (J y) := by
  apply real_trace_L1_ext
  intro B hB A
  change boundedPairing A (realSetIntegral B (spectralReductionValue J (rankOneOp x y))) = _
  rw [spectral_reduction_value_pairing J _ B hB A]
  exact (spectral_dyad_set_pairing J x y B hB A).symm

theorem spectral_reduction_norm (T : FockTraceClass ι) : ‖spectralReduction J T‖ ≤ ‖T‖ :=
  spectral_reduction_value_norm J T

theorem spectral_reduction_pairing (T : FockTraceClass ι)
    (B : Set ℝ) (hB : MeasurableSet B) (A : FockOperator κ) :
    boundedPairing A (realSetIntegral B (spectralReduction J T)) =
      boundedPairing (spectralOutcomeObservable J B hB A) T :=
  spectral_reduction_value_pairing J T B hB A

/-- Every complex input retains its exact trace after integrating the outcome density. -/
theorem spectral_reduction_trace (T : FockTraceClass ι) :
    trace (realSetIntegral Set.univ (spectralReduction J T))=trace T := by
  have he : trace.comp ((realSetIntegral Set.univ).comp (spectralReduction J)) = trace := by
    apply trace_map_ext_matrix_units
    intro i j
    simp only [ContinuousLinearMap.comp_apply,spectral_reduction_dyad,rankOneOp_trace,
      real_set_integral_apply,Measure.restrict_univ]
    rw [← trace.integral_comp_comm (L1.integrable_coeFn (realL2Dyad (J (ket i)) (J (ket j))))]
    calc
      _ = ∫ q : ℝ, inner ℂ (J (ket j) q) (J (ket i) q) := by
        apply integral_congr_ae
        filter_upwards [real_L2_dyad_ae (J (ket i)) (J (ket j))] with q hq
        rw [hq,rankOneOp_trace]
      _ = _ := by rw [← MeasureTheory.L2.inner_def]; exact J.inner_map_map _ _
  exact congrArg (fun L : FockTraceClass ι →L[ℂ] ℂ => L T) he

end Reduction
end Inflation.Bosonic

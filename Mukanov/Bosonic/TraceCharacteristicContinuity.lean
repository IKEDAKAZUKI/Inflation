import Mukanov.Bosonic.DisplacementContinuity
import Mukanov.Bosonic.ExponentialTraceDensity
import Mukanov.Bosonic.TracePairing

/-! Continuity of the actual characteristic function for EVERY trace-class
input. Positivity, normalization, finite energy and Gaussianity are not required.
The proof uses a uniform trace-pairing bound and trace-norm density; it does not
replace strong continuity by a false operator-norm continuity assertion.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Mukanov.Bosonic
open Filter Topology InnerProductSpace
namespace FockTraceClass

/-- The literal bounded trace pairing with the constructed displacement. -/
def displacementCharacteristic (T : FockTraceClass ℕ) (α : ℂ) : ℂ :=
  boundedPairing (displacement α) T

lemma displacement_operator_norm_le (α : ℂ) : ‖displacement α‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound (displacement α) (by norm_num : (0 : ℝ) ≤ 1)
  intro x
  simpa only [one_mul] using displacement_norm_le α x

/-- A bound on ALL inputs, uniform in the Weyl amplitude. -/
theorem displacement_characteristic_bound (T : FockTraceClass ℕ) (α : ℂ) :
    ‖displacementCharacteristic T α‖ ≤ ‖T‖ := by
  exact (bounded_pairing_bound (displacement α) T).trans
    (by simpa using mul_le_mul_of_nonneg_right (displacement_operator_norm_le α) (norm_nonneg T))

lemma displacement_characteristic_rankOne (u v : FockSpace ℕ) (α : ℂ) :
    displacementCharacteristic (rankOneOp u v) α = inner ℂ v (displacement α u) := by
  simp only [displacementCharacteristic, boundedPairing, ContinuousLinearMap.comp_apply,
    sandwich_rankOne, ContinuousLinearMap.adjoint_one, ContinuousLinearMap.one_apply,
    rankOneOp_trace]

/-- Equicontinuity is in the TRACE-CLASS INPUT, not in the amplitude. -/
lemma displacement_characteristic_equicontinuous :
    Equicontinuous (fun α : ℂ => (boundedPairing (displacement α) : FockTraceClass ℕ → ℂ)) := by
  apply Metric.equicontinuous_of_continuity_modulus (fun r : ℝ => r) tendsto_id
  intro T S α
  simp only [dist_eq_norm, ← map_sub]
  exact displacement_characteristic_bound (T-S) α

/-- Continuity for all trace-class inputs is a derived theorem, not a hypothesis
of a characteristic-defined channel structure. -/
theorem displacement_characteristic_continuous (T : FockTraceClass ℕ) :
    Continuous (displacementCharacteristic T) := by
  apply continuous_iff_continuousAt.mpr
  intro α
  change ContinuousAt (fun β : ℂ => boundedPairing (displacement β) T) α
  have hc : IsClosed {S : FockTraceClass ℕ | ContinuousAt (fun β : ℂ => boundedPairing (displacement β) S) α} :=
    displacement_characteristic_equicontinuous.isClosed_setOfPred_tendsto
      (boundedPairing (displacement α)).continuous
  have hs : ∀ S ∈ Submodule.span ℂ (Set.range (fun p : ℂ × ℂ =>
      rankOneOp (exponentialVector p.1) (exponentialVector p.2))),
      ContinuousAt (fun β : ℂ => boundedPairing (displacement β) S) α := by
    intro S hS
    induction hS using Submodule.span_induction with
    | mem S hS =>
      obtain ⟨⟨z,w⟩, rfl⟩ := hS
      simpa only [boundedPairing, ContinuousLinearMap.comp_apply, sandwich_rankOne,
        ContinuousLinearMap.adjoint_one, ContinuousLinearMap.one_apply, rankOneOp_trace,
        Function.comp_def, innerSL_apply_apply] using!
        ((innerSL ℂ (exponentialVector w)).continuous.comp
          (displacement_strongly_continuous (exponentialVector z))).continuousAt (x := α)
    | zero =>
      simpa only [map_zero] using
        (continuousAt_const : ContinuousAt (fun _ : ℂ => (0 : ℂ)) α)
    | add S R hS hR ihS ihR =>
      simpa only [map_add, Pi.add_apply] using! ihS.add ihR
    | smul c S hS ih =>
      simpa only [map_smul, Pi.smul_apply] using! ih.const_smul c
  apply closure_minimal hs hc
  change T ∈ (Submodule.span ℂ (Set.range (fun p : ℂ × ℂ =>
    rankOneOp (exponentialVector p.1) (exponentialVector p.2)))).topologicalClosure
  rw [exponential_dyads_total]
  trivial

end FockTraceClass
end Mukanov.Bosonic

import Mukanov.Bosonic.DisplacementLaws
import Mathlib.Topology.MetricSpace.Equicontinuity

/-! Strong continuity; no false operator-norm continuity claim. -/
noncomputable section
namespace Mukanov.Bosonic
open Filter Topology InnerProductSpace

/-- Hilbert-norm continuity is derived from the already proved kernel. -/
theorem exponential_vector_continuous : Continuous exponentialVector := by
  apply continuous_iff_continuousAt.mpr
  intro w
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hs : Continuous (fun z : ℂ => ‖exponentialVector z - exponentialVector w‖ ^ 2) := by
    simp_rw [@norm_sub_sq ℂ, exponential_vector_norm_sq, exponential_vector_inner]
    fun_prop
  have h := (Real.continuous_sqrt.comp hs).continuousAt (x := w)
  simp only [ContinuousAt, Function.comp_def, Real.sqrt_sq (norm_nonneg _),
    sub_self, norm_zero] at h
  norm_num at h
  exact h

lemma displaced_exponential_continuous (z : ℂ) : Continuous (fun α => displacedExponential α z) := by
  unfold displacedExponential displacementMultiplier
  exact (by fun_prop : Continuous (fun α : ℂ =>
    Complex.exp (-star α * α / 2 - star α * z))).smul
      (exponential_vector_continuous.comp (continuous_const.add continuous_id))

lemma displacement_synthesis_continuous (a : ℂ →₀ ℂ) :
    Continuous (fun α => displacement α (exponentialSynthesis a)) := by
  simp only [exponentialSynthesis, Finsupp.linearCombination_apply, Finsupp.sum,
    map_sum, map_smul, displacement_exponential]
  apply continuous_finsetSum
  intro z _
  exact (continuous_const : Continuous (fun _ : ℂ => a z)).smul
    (displaced_exponential_continuous z)

/-- Uniform equicontinuity in the vector argument, not in the amplitude. -/
lemma displacement_equicontinuous :
    Equicontinuous (fun α : ℂ => (displacement α : FockSpace ℕ → FockSpace ℕ)) := by
  apply Metric.equicontinuous_of_continuity_modulus (fun r : ℝ => r) tendsto_id
  intro x y α
  simp only [dist_eq_norm, ← map_sub, displacement_norm, le_refl]

/-- The constructed unitary representation is strongly continuous on EVERY
Fock vector, with no finite-support or finite-energy assumption. -/
theorem displacement_strongly_continuous (x : FockSpace ℕ) :
    Continuous (fun α : ℂ => displacement α x) := by
  apply continuous_iff_continuousAt.mpr
  intro α
  refine exponential_synthesis_dense.induction_on x
    (displacement_equicontinuous.isClosed_setOfPred_tendsto (displacement α).continuous) ?_
  intro a
  exact (displacement_synthesis_continuous a).continuousAt

end Mukanov.Bosonic

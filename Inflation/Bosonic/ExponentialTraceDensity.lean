import Inflation.Bosonic.Displacement
import Inflation.Bosonic.TraceMatrixUnits

/-! Off-diagonal exponential dyads determine maps on the ORIGINAL trace norm.
This is a consequence of Hilbert totality and actual rank-one continuity,
not an axiom about coherent states. -/
noncomputable section
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace
namespace FockTraceClass

lemma rankOneOp_continuous_left {ι : Type*} (y : FockSpace ι) :
    Continuous (fun x : FockSpace ι => rankOneOp x y) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  exact rankOneOp_tendsto (fun z => z) (fun _ => y) x y tendsto_id tendsto_const_nhds

lemma rankOneOp_continuous_right {ι : Type*} (x : FockSpace ι) :
    Continuous (fun y : FockSpace ι => rankOneOp x y) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  exact rankOneOp_tendsto (fun _ => x) (fun z => z) x y tendsto_const_nhds tendsto_id

/-- Literal span density in the original CFC trace norm, for off-diagonal dyads. -/
theorem exponential_dyads_total :
    (Submodule.span ℂ (Set.range (fun p : ℂ × ℂ =>
      rankOneOp (exponentialVector p.1) (exponentialVector p.2)))).topologicalClosure = ⊤ := by
  let S := Submodule.span ℂ (Set.range (fun p : ℂ × ℂ =>
    rankOneOp (exponentialVector p.1) (exponentialVector p.2)))
  let K := S.topologicalClosure
  have hK : IsClosed (K : Set (FockTraceClass ℕ)) := S.isClosed_topologicalClosure
  have he (z w : ℂ) : rankOneOp (exponentialVector z) (exponentialVector w) ∈ K :=
    S.le_topologicalClosure (Submodule.subset_span (Set.mem_range_self (z,w)))
  have hs (a b : ℂ →₀ ℂ) : rankOneOp (exponentialSynthesis a) (exponentialSynthesis b) ∈ K := by
    simp only [exponentialSynthesis, Finsupp.linearCombination_apply, Finsupp.sum,
      rankOneOp_sum_left]
    apply K.sum_mem
    intro z hz
    rw [rankOneOp_smul_left, rankOneOp_sum_right]
    apply K.smul_mem
    apply K.sum_mem
    intro w hw
    rw [rankOneOp_smul_right]
    exact K.smul_mem _ (he z w)
  have hr (x y : FockSpace ℕ) : rankOneOp x y ∈ K := by
    refine exponential_synthesis_dense.induction_on x
      (hK.preimage (rankOneOp_continuous_left y)) ?_
    intro a
    refine exponential_synthesis_dense.induction_on y
      (hK.preimage (rankOneOp_continuous_right (exponentialSynthesis a))) ?_
    intro b
    exact hs a b
  apply eq_top_iff.mpr
  intro T _
  obtain ⟨u,v,habs,hbound,hT⟩ := fock_trace_class_nuclear_series T
  exact hK.mem_of_tendsto hT (Filter.Eventually.of_forall (fun s =>
    K.sum_mem (fun i hi => hr (u i) (v i))))

/-- Full trace-class map identification, from ALL off-diagonal coherent dyads.
No positivity, normalization, energy or Gaussianity assumption on the input. -/
theorem trace_map_ext_exponential {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (F G : FockTraceClass ℕ →L[ℂ] E)
    (h : ∀ z w : ℂ, F (rankOneOp (exponentialVector z) (exponentialVector w)) =
      G (rankOneOp (exponentialVector z) (exponentialVector w))) : F = G := by
  have hs : ∀ a b : ℂ →₀ ℂ, F (rankOneOp (exponentialSynthesis a) (exponentialSynthesis b)) =
      G (rankOneOp (exponentialSynthesis a) (exponentialSynthesis b)) := by
    intro a b
    simp only [exponentialSynthesis, Finsupp.linearCombination_apply, Finsupp.sum,
      rankOneOp_sum_left, rankOneOp_sum_right, rankOneOp_smul_left, rankOneOp_smul_right,
      map_sum, map_smul, h]
  have hr : ∀ x y : FockSpace ℕ, F (rankOneOp x y) = G (rankOneOp x y) := by
    intro x y
    refine exponential_synthesis_dense.induction_on x
      (isClosed_eq (F.continuous.comp (rankOneOp_continuous_left y))
        (G.continuous.comp (rankOneOp_continuous_left y))) ?_
    intro a
    refine exponential_synthesis_dense.induction_on y
      (isClosed_eq (F.continuous.comp (rankOneOp_continuous_right (exponentialSynthesis a)))
        (G.continuous.comp (rankOneOp_continuous_right (exponentialSynthesis a)))) ?_
    intro b
    exact hs a b
  exact trace_map_ext_matrix_units F G (fun i j => hr (ket i) (ket j))

end FockTraceClass
end Inflation.Bosonic

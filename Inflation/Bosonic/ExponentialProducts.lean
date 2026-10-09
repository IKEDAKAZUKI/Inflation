import Inflation.Bosonic.ProductStates
import Inflation.Bosonic.ExponentialVectors

/-! Totality of coherent products in the original two-mode Fock space.
This reuses the ORIGINAL tensor insertion maps, not a replacement tensor model.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace

/-- Product exponential vectors span a dense subspace of the original two-mode
space. Totality is a theorem, not a field supplied to the generator result. -/
theorem exponential_product_total :
    (Submodule.span ℂ (Set.range (fun p : ℂ × ℂ =>
      fockProduct (exponentialVector p.1) (exponentialVector p.2)))).topologicalClosure = ⊤ := by
  let S := Submodule.span ℂ (Set.range (fun p : ℂ × ℂ =>
    fockProduct (exponentialVector p.1) (exponentialVector p.2)))
  let K := S.topologicalClosure
  have hK : IsClosed (K : Set (FockSpace (ℕ × ℕ))) := S.isClosed_topologicalClosure
  have hleft (w : ℂ) (x : FockSpace ℕ) : fockProduct x (exponentialVector w) ∈ K := by
    have hspan : ∀ x ∈ Submodule.span ℂ (Set.range exponentialVector),
        fockRightEmbed (exponentialVector w) x ∈ K := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨z, rfl⟩ := hx
        exact S.le_topologicalClosure (Submodule.subset_span (Set.mem_range_self (z,w)))
      | zero => simpa only [map_zero] using K.zero_mem
      | add x y hx hy ihx ihy => simpa only [map_add] using K.add_mem ihx ihy
      | smul c x hx ih => simpa only [map_smul] using K.smul_mem c ih
    have hc : IsClosed {x : FockSpace ℕ | fockRightEmbed (exponentialVector w) x ∈ K} :=
      hK.preimage (fockRightEmbed (exponentialVector w)).continuous
    apply closure_minimal hspan hc
    change x ∈ (Submodule.span ℂ (Set.range exponentialVector)).topologicalClosure
    rw [exponential_vector_total]
    trivial
  have hr (x y : FockSpace ℕ) : fockProduct x y ∈ K := by
    have hspan : ∀ y ∈ Submodule.span ℂ (Set.range exponentialVector),
        fockLeftEmbed x y ∈ K := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨w, rfl⟩ := hy
        exact hleft w x
      | zero => simpa only [map_zero] using K.zero_mem
      | add y z hy hz ihy ihz => simpa only [map_add] using K.add_mem ihy ihz
      | smul c y hy ih => simpa only [map_smul] using K.smul_mem c ih
    have hc : IsClosed {y : FockSpace ℕ | fockLeftEmbed x y ∈ K} :=
      hK.preimage (fockLeftEmbed x).continuous
    apply closure_minimal hspan hc
    change y ∈ (Submodule.span ℂ (Set.range exponentialVector)).topologicalClosure
    rw [exponential_vector_total]
    trivial
  change K = ⊤
  apply eq_top_iff.mpr
  intro psi _
  have hsum := (fockBasis (ℕ × ℕ)).hasSum_repr psi
  apply hK.mem_of_tendsto hsum
  apply Filter.Eventually.of_forall
  intro s
  apply K.sum_mem
  intro p hp
  apply K.smul_mem
  rcases p with ⟨i,j⟩
  have hh := hr (ket i) (ket j)
  rw [fock_product_kets] at hh
  simpa only [ket] using! hh

end Inflation.Bosonic

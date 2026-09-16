import Mukanov.Persistent.UVPositiveScale

namespace Mukanov
open Set Filter Topology
open scoped Matrix.Norms.L2Operator

/-- Compatible finite continuations glue to one fundamental matrix on the
entire positive half-line. No extension through the singular endpoint is asserted. -/
theorem hamiltonian_global_fundamental {F K : ℝ → Mat4} {a : ℝ}
    (ha : 0 < a) (hcK : ContinuousOn K (Ioi 0))
    (hK : ∀ x > 0, (K x).transpose * omega4 + omega4 * K x = 0)
    (hF : ∀ x > a, HasDerivAt F (K x * F x) x)
    (hsF : ∀ x > a, IsPaperSymplectic (F x)) :
    ∃ W : ℝ → Mat4,
      (∀ x > 0, HasDerivAt W (K x * W x) x) ∧
      (∀ x > 0, IsPaperSymplectic (W x)) ∧
      (∀ x > a, W x = F x) := by
  classical
  have localData (x : Ioi (0 : ℝ)) :
      ∃ c : ℝ, ∃ E : ℝ → Mat4, 0 < c ∧ c < x.val ∧ c ≤ a ∧
        (∀ u > c, HasDerivAt E (K u * E u) u) ∧
        (∀ u > c, IsPaperSymplectic (E u)) ∧
        (∀ u > a, E u = F u) := by
    have hx0 : 0 < x.val := x.property
    let c := min a (x.val / 2)
    have hc : 0 < c := lt_min ha (div_pos hx0 (by norm_num))
    have hcx : c < x.val := (min_le_right _ _).trans_lt (by linarith)
    have hca : c ≤ a := min_le_left _ _
    obtain ⟨E, hd, hs, ht⟩ := hamiltonian_fundamental_extend hc hca
      (show a < a + 1 by linarith) hcK hK hF hsF
    exact ⟨c, E, hc, hcx, hca, hd, hs, ht⟩
  choose c E hc hcx hca hd hs ht using localData
  let W : ℝ → Mat4 := fun x => if hx : 0 < x then E ⟨x, hx⟩ x else 1
  have agree (z : Ioi (0 : ℝ)) {y : ℝ} (hy : c z < y) : W y = E z y := by
    have hy0 : 0 < y := (hc z).trans hy
    have hw : W y = E ⟨y, hy0⟩ y := dif_pos hy0
    rw [hw]
    exact (raw_extensions_agree (hd z) (hd ⟨y, hy0⟩) (hs z)
      (fun u hu => hK u ((hc z).trans hu))
      (fun u hu => (ht z u hu).trans (ht ⟨y, hy0⟩ u hu).symm)
      y (max_lt hy (hcx ⟨y, hy0⟩))).symm
  refine ⟨W, ?_, ?_, ?_⟩
  · intro x hx
    let z : Ioi (0 : ℝ) := ⟨x, hx⟩
    rw [agree z (hcx z)]
    apply (hd z x (hcx z)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds (hcx z)] with y hy
    exact agree z hy
  · intro x hx
    let z : Ioi (0 : ℝ) := ⟨x, hx⟩
    rw [agree z (hcx z)]
    exact hs z x (hcx z)
  · intro x hx
    have hx0 : 0 < x := ha.trans hx
    change (if h : 0 < x then E ⟨x, h⟩ x else 1) = F x
    rw [dif_pos hx0]
    exact ht ⟨x, hx0⟩ x hx

/-- The glued positive-domain solution is unique once its tail is fixed. -/
theorem hamiltonian_global_fundamental_unique {W V K F : ℝ → Mat4} {a : ℝ}
    (hW : ∀ x > 0, HasDerivAt W (K x * W x) x)
    (hV : ∀ x > 0, HasDerivAt V (K x * V x) x)
    (hs : ∀ x > 0, IsPaperSymplectic (W x))
    (hK : ∀ x > 0, (K x).transpose * omega4 + omega4 * K x = 0)
    (hWT : ∀ x > a, W x = F x) (hVT : ∀ x > a, V x = F x) :
    ∀ x > 0, W x = V x := by
  simpa only [max_self] using raw_extensions_agree hW hV hs hK
    (fun x hx => (hWT x hx).trans (hVT x hx).symm)

end Mukanov

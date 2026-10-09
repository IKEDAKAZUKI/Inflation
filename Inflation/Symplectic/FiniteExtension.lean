import Inflation.Analysis.FiniteCoefficient

namespace Inflation
open Set Filter Topology
open scoped Matrix.Norms.L2Operator

/-- Extend a Hamiltonian fundamental matrix from a tail through a finite
interval, using constructed propagation and uniqueness on the overlap. -/
theorem hamiltonian_fundamental_extend {F K : ℝ → Mat4} {ell c a b : ℝ}
    (hlc : ell < c) (hca : c ≤ a) (hab : a < b)
    (hcK : ContinuousOn K (Ioi ell))
    (hK : ∀ x ∈ Ioi ell, (K x).transpose*omega4+omega4*K x=0)
    (hF : ∀ x ∈ Ioi a, HasDerivAt F (K x*F x) x)
    (hsF : ∀ x ∈ Ioi a, IsPaperSymplectic (F x)) :
    ∃ E : ℝ → Mat4,
      (∀ x ∈ Ioi c, HasDerivAt E (K x*E x) x) ∧
      (∀ x ∈ Ioi c, IsPaperSymplectic (E x)) ∧
      (∀ x ∈ Ioi a, E x=F x) := by
  have hsub : Icc c (b+1) ⊆ Ioi ell := fun _ hx => hlc.trans_le hx.1
  obtain ⟨H,_hHc,hHb,hHd,hHs⟩ := finite_interval_fundamental (y := b)
    (show c ≤ b+1 by linarith) (hcK.mono hsub) (fun x hx => hK x (hsub hx))
  let L : ℝ → Mat4 := fun x => H x*F b
  have hdL : ∀ x ∈ Ioo c (b+1), HasDerivAt L (K x*L x) x := by
    intro x hx
    simpa only [mul_assoc] using (hHd x hx).mul_const (F b)
  have hLF : ∀ x ∈ Ioo a (b+1), L x=F x := by
    apply fundamental_solutions_eq_on_open isOpen_Ioo (convex_Ioo a (b+1))
      (fun x hx => hF x hx.1)
      (fun x hx => hdL x ⟨hca.trans_lt hx.1,hx.2⟩)
      (fun x hx => hsF x hx.1)
      (fun x hx => hK x (hlc.trans_le (hca.trans hx.1.le)))
      (show b ∈ Ioo a (b+1) from ⟨hab,by linarith⟩)
    change H b*F b=F b
    rw [hHb,one_mul]
  let E : ℝ → Mat4 := fun x => if x<b then L x else F x
  have hdE : ∀ x ∈ Ioi c, HasDerivAt E (K x*E x) x := by
    intro x hx
    by_cases hxb : x<b
    · have hd := hdL x ⟨hx,by linarith⟩
      have he : E x=L x := if_pos hxb
      rw [he]
      apply hd.congr_of_eventuallyEq
      filter_upwards [gt_mem_nhds hxb] with y hy
      exact if_pos hy
    · have hxa : a<x := hab.trans_le (le_of_not_gt hxb)
      have he : E x=F x := if_neg hxb
      rw [he]
      apply (hF x hxa).congr_of_eventuallyEq
      by_cases hxe : x=b
      · subst x
        filter_upwards [isOpen_Ioo.mem_nhds (show b ∈ Ioo a (b+1) from ⟨hab,by linarith⟩)] with y hy
        by_cases hyb : y<b
        · change (if y<b then L y else F y)=F y
          rw [if_pos hyb,hLF y hy]
        · exact if_neg hyb
      · have hbx : b<x := lt_of_le_of_ne (le_of_not_gt hxb) (Ne.symm hxe)
        filter_upwards [lt_mem_nhds hbx] with y hy
        exact if_neg (not_lt.mpr hy.le)
  refine ⟨E,hdE,?_,?_⟩
  · intro x _hx
    dsimp only [E]
    split_ifs
    · exact paperSymplectic_mul (hHs x) (hsF b hab)
    · exact hsF x (hab.trans_le (le_of_not_gt ‹¬x<b›))
  · intro x hx
    dsimp only [E]
    split_ifs with hxb
    · exact hLF x ⟨hx,by linarith⟩
    · rfl

end Inflation

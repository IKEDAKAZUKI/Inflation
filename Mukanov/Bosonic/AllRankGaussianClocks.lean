import Mukanov.Bosonic.AllRankGaussianZero
import Mukanov.Bosonic.QSIExactClocks

/-! Exact-zero and EB event sets for any actual physical Gaussian family.
Pointwise equality suffices, including families with revivals and empty sets. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mukanov.Bosonic
open scoped ENNReal

theorem actual_gaussian_zero_event_sets (C : ℝ → FockChannel ℕ ℕ)
    (Phi : ℝ → GaussianChannel1)
    (hC : ∀ t, 0 ≤ t → ActualGaussianWeylLaw (C t) (Phi t).X (Phi t).Y)
    (hCP : ∀ t, 0 ≤ t → (Phi t).Physical) (n : ℝ) (hn : 0 < n) :
    {t : ℝ | 0 ≤ t ∧ Real.log ‖(C t).sourceTMSVOutputPT n hn‖=0} =
      {t : ℝ | 0 ≤ t ∧ (C t).IsEntanglementBreaking} := by
  apply physical_event_set_congr
  intro t ht
  exact actual_gaussian_source_log_zero_iff_eb (C t) (Phi t) (hC t ht) (hCP t ht) n hn

/-- Extended-infimum equality follows from the original event-set equality.
No nonempty event or finite first hitting time is assumed. -/
theorem actual_gaussian_exact_zero_clock (C : ℝ → FockChannel ℕ ℕ)
    (Phi : ℝ → GaussianChannel1)
    (hC : ∀ t, 0 ≤ t → ActualGaussianWeylLaw (C t) (Phi t).X (Phi t).Y)
    (hCP : ∀ t, 0 ≤ t → (Phi t).Physical) (n : ℝ) (hn : 0 < n) :
    physicalEventClock (fun t => Real.log ‖(C t).sourceTMSVOutputPT n hn‖=0) =
      physicalEventClock (fun t => (C t).IsEntanglementBreaking) :=
  congrArg (fun S : Set ℝ => sInf (ENNReal.ofReal '' S))
    (actual_gaussian_zero_event_sets C Phi hC hCP n hn)

/-- Every strictly positive finite source energy parameter gives the same exact clock. -/
theorem actual_gaussian_zero_clock_independent_of_n (C : ℝ → FockChannel ℕ ℕ)
    (Phi : ℝ → GaussianChannel1)
    (hC : ∀ t, 0 ≤ t → ActualGaussianWeylLaw (C t) (Phi t).X (Phi t).Y)
    (hCP : ∀ t, 0 ≤ t → (Phi t).Physical) (n m : ℝ) (hn : 0 < n) (hm : 0 < m) :
    physicalEventClock (fun t => Real.log ‖(C t).sourceTMSVOutputPT n hn‖=0) =
      physicalEventClock (fun t => Real.log ‖(C t).sourceTMSVOutputPT m hm‖=0) :=
  (actual_gaussian_exact_zero_clock C Phi hC hCP n hn).trans
    (actual_gaussian_exact_zero_clock C Phi hC hCP m hm).symm

end Mukanov.Bosonic

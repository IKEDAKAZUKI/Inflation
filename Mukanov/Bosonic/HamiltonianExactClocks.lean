import Mukanov.Bosonic.HamiltonianGaussianOutput
import Mukanov.Bosonic.AllRankGaussianClocks

/-! Hamiltonian-energy input clocks use the actual once-prepared source.
Equality of the original nonnegative-time event sets precedes infima; no
monotonicity, nonempty event set, or finite hitting time is assumed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mukanov.Bosonic
open scoped ENNReal

theorem hamiltonian_source_zero_event_sets (C : ℝ → FockChannel ℕ ℕ) (Phi : ℝ → GaussianChannel1)
    (hC : ∀ t, 0 ≤ t → ActualGaussianWeylLaw (C t) (Phi t).X (Phi t).Y)
    (hCP : ∀ t, 0 ≤ t → (Phi t).Physical)
    (h : Mat2) (hh : h.PosDef) (n : ℝ) (hn : 0 < n) :
    {t : ℝ | 0 ≤ t ∧ Real.log ‖(hamiltonianInputChannel (C t) h hh).sourceTMSVOutputPT n hn‖=0} =
      {t : ℝ | 0 ≤ t ∧ (C t).IsEntanglementBreaking} := by
  apply physical_event_set_congr
  intro t ht
  exact hamiltonian_source_log_zero_iff_eb (C t) (Phi t) (hC t ht) (hCP t ht) h hh n hn

/-- Exact equality also covers revivals and empty event sets. -/
theorem hamiltonian_source_exact_zero_clock (C : ℝ → FockChannel ℕ ℕ) (Phi : ℝ → GaussianChannel1)
    (hC : ∀ t, 0 ≤ t → ActualGaussianWeylLaw (C t) (Phi t).X (Phi t).Y)
    (hCP : ∀ t, 0 ≤ t → (Phi t).Physical)
    (h : Mat2) (hh : h.PosDef) (n : ℝ) (hn : 0 < n) :
    physicalEventClock (fun t => Real.log ‖(hamiltonianInputChannel (C t) h hh).sourceTMSVOutputPT n hn‖=0) =
      physicalEventClock (fun t => (C t).IsEntanglementBreaking) :=
  congrArg (fun S : Set ℝ => sInf (ENNReal.ofReal '' S))
    (hamiltonian_source_zero_event_sets C Phi hC hCP h hh n hn)

/-- Exact-zero clocks do not depend on the positive input Hamiltonian or finite positive probe size. -/
theorem hamiltonian_source_zero_clock_independent (C : ℝ → FockChannel ℕ ℕ) (Phi : ℝ → GaussianChannel1)
    (hC : ∀ t, 0 ≤ t → ActualGaussianWeylLaw (C t) (Phi t).X (Phi t).Y)
    (hCP : ∀ t, 0 ≤ t → (Phi t).Physical)
    (h k : Mat2) (hh : h.PosDef) (hk : k.PosDef) (n m : ℝ) (hn : 0 < n) (hm : 0 < m) :
    physicalEventClock (fun t => Real.log ‖(hamiltonianInputChannel (C t) h hh).sourceTMSVOutputPT n hn‖=0) =
      physicalEventClock (fun t => Real.log ‖(hamiltonianInputChannel (C t) k hk).sourceTMSVOutputPT m hm‖=0) :=
  (hamiltonian_source_exact_zero_clock C Phi hC hCP h hh n hn).trans
    (hamiltonian_source_exact_zero_clock C Phi hC hCP k hk m hm).symm

/-- The budget parameter is fixed once, rather than changing with output time. -/
theorem original_hamiltonian_budget_clock (C : ℝ → FockChannel ℕ ℕ) (Phi : ℝ → GaussianChannel1)
    (hC : ∀ t, 0 ≤ t → ActualGaussianWeylLaw (C t) (Phi t).X (Phi t).Y)
    (hCP : ∀ t, 0 ≤ t → (Phi t).Physical)
    (h : Mat2) (hh : h.PosDef) (E : ℝ) (hE : 0 < E) :
    ∃ (n : ℝ) (hn : 0 < n)
      (he : HasFiniteFockEnergy (hamiltonianPreparedSource h hh n hn).operator),
      quadraticInputEnergy h (hamiltonianPreparedSource h hh n hn) he-inputHamiltonianFrequency h/2 = E ∧
      physicalEventClock (fun t => Real.log ‖(hamiltonianInputChannel (C t) h hh).sourceTMSVOutputPT n hn‖=0) =
        physicalEventClock (fun t => (C t).IsEntanglementBreaking) := by
  obtain ⟨n,hn,he,_,henergy⟩ := hamiltonian_source_budget h hh E hE
  exact ⟨n,hn,he,henergy,hamiltonian_source_exact_zero_clock C Phi hC hCP h hh n hn⟩

end Mukanov.Bosonic

import Mathlib

namespace Mukanov

/-- Abstract channel calculus sufficient for the finite-turn CP-divisibility
argument. -/
structure ChannelCalculus where
  Channel : Type
  comp : Channel → Channel → Channel
  IsCPTP : Channel → Prop
  IsEB : Channel → Prop
  eb_postprocess : ∀ {Φ Ψ}, IsEB Φ → IsCPTP Ψ → IsEB (comp Ψ Φ)

namespace ChannelCalculus

/-- A channel family is CP-divisible when every later map factors through the
earlier map by CPTP post-processing. -/
def CPDivisible (C : ChannelCalculus) (Φ : ℝ → C.Channel) : Prop :=
  ∀ ⦃a b : ℝ⦄, a ≤ b → ∃ V : C.Channel,
    C.IsCPTP V ∧ Φ b = C.comp V (Φ a)

/-- Proposition 7 (`prop:eb_revival_cp_indivisible`): EB at an earlier time
followed by non-EB at a later time rules out CP divisibility. -/
theorem eb_revival_excludes_cpDivisible
    (C : ChannelCalculus)
    (Φ : ℝ → C.Channel)
    {a b : ℝ}
    (hab : a ≤ b)
    (hEBa : C.IsEB (Φ a))
    (hNotEBb : ¬ C.IsEB (Φ b)) :
    ¬ C.CPDivisible Φ := by
  intro hdiv
  obtain ⟨V, hV, hfac⟩ := hdiv hab
  apply hNotEBb
  rw [hfac]
  exact C.eb_postprocess hEBa hV

end ChannelCalculus

export ChannelCalculus (eb_revival_excludes_cpDivisible)

end Mukanov

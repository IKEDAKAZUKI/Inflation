import Mathlib

/-! Local sign equivalences at the unique zero of a strictly monotone branch. -/
noncomputable section
set_option autoImplicit false
namespace Mukanov
open Set

theorem strict_anti_root_sign {f : ℝ → ℝ} {I : Set ℝ} {r x : ℝ}
    (hm : StrictAntiOn f I) (hr : r ∈ I) (hz : f r=0) (hx : x ∈ I) :
    (f x=0 ↔ x=r) ∧ (f x<0 ↔ r<x) := by
  constructor
  · constructor
    · intro h
      exact hm.injOn hx hr (h.trans hz.symm)
    · rintro rfl
      exact hz
  · constructor
    · intro h
      by_contra hn
      rcases lt_or_eq_of_le (not_lt.mp hn) with hlt|heq
      · have hh := hm hx hr hlt
        rw [hz] at hh
        linarith
      · rw [heq,hz] at h
        exact lt_irrefl 0 h
    · intro h
      simpa only [hz] using hm hr hx h

theorem strict_mono_root_sign {f : ℝ → ℝ} {I : Set ℝ} {r x : ℝ}
    (hm : StrictMonoOn f I) (hr : r ∈ I) (hz : f r=0) (hx : x ∈ I) :
    (f x=0 ↔ x=r) ∧ (f x<0 ↔ x<r) := by
  constructor
  · constructor
    · intro h
      exact hm.injOn hx hr (h.trans hz.symm)
    · rintro rfl
      exact hz
  · constructor
    · intro h
      by_contra hn
      rcases lt_or_eq_of_le (not_lt.mp hn) with hlt|heq
      · have hh := hm hr hx hlt
        rw [hz] at hh
        linarith
      · rw [← heq,hz] at h
        exact lt_irrefl 0 h
    · intro h
      simpa only [hz] using hm hx hr h

end Mukanov

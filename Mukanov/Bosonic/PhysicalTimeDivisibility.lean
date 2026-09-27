import Mukanov.Bosonic.LocalNegativity

/-! Physical-time versions of actual channel divisibility and the same-input
TMSV diagnostic. The domain is an arbitrary set, so no condition is imposed
before the preparation surface. No Gaussian or covariance conclusion is
assumed. These results do not certify the manuscript's numerical revival. -/
noncomputable section
namespace Mukanov.Bosonic.FockChannel

/-- Actual intermediate channels, on the requested time domain only. -/
def IsCPDivisibleOn {ι : Type} (I : Set ℝ) (C : ℝ → FockChannel ι ι) : Prop :=
  ∀ a ∈ I, ∀ b ∈ I, a ≤ b → ∃ D : FockChannel ι ι, C b = D.comp (C a)

@[simp] theorem cpDivisibleOn_univ {ι : Type} (C : ℝ → FockChannel ι ι) :
    IsCPDivisibleOn Set.univ C ↔ IsCPDivisible C := by
  simp only [IsCPDivisibleOn, IsCPDivisible, Set.mem_univ, forall_const]

/-- Restrict a proved divisibility property without extending its domain. -/
theorem cpDivisibleOn_mono {ι : Type} {I J : Set ℝ} {C : ℝ → FockChannel ι ι}
    (hC : IsCPDivisibleOn I C) (hJI : J ⊆ I) : IsCPDivisibleOn J C := by
  intro a ha b hb hab
  exact hC a (hJI ha) b (hJI hb) hab

/-- All-real divisibility implies its physical-domain restriction. -/
theorem cpDivisible_on_of_cpDivisible {ι : Type} (C : ℝ → FockChannel ι ι)
    (hC : IsCPDivisible C) (I : Set ℝ) : IsCPDivisibleOn I C := by
  intro a _ b _ hab
  exact hC a b hab

/-- EB cannot be lost inside a divisible physical time domain. -/
theorem eb_persistent_on {ι : Type} {I : Set ℝ} (C : ℝ → FockChannel ι ι)
    (hC : IsCPDivisibleOn I C) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I)
    (hab : a ≤ b) (hea : (C a).IsEntanglementBreaking) :
    (C b).IsEntanglementBreaking := by
  obtain ⟨D, hD⟩ := hC a ha b hb hab
  rw [hD]
  exact eb_postprocessing D (C a) hea

/-- A revival within the domain disproves divisibility ON THAT DOMAIN. -/
theorem eb_revival_not_cpDivisibleOn {ι : Type} {I : Set ℝ}
    (C : ℝ → FockChannel ι ι) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I)
    (hab : a ≤ b) (hea : (C a).IsEntanglementBreaking)
    (heb : ¬(C b).IsEntanglementBreaking) : ¬IsCPDivisibleOn I C := by
  intro hC
  exact heb (eb_persistent_on C hC ha hb hab hea)

/-- The same actual TMSV input is fixed throughout the physical time domain. -/
theorem source_tmsv_log_antitoneOn_of_cpDivisibleOn {I : Set ℝ}
    (C : ℝ → FockChannel ℕ ℕ) (hC : IsCPDivisibleOn I C) (n : ℝ) (hn : 0 < n) :
    AntitoneOn (fun t => Real.log ‖sourceTMSVOutputPT (C t) n hn‖) I := by
  intro a ha b hb hab
  obtain ⟨D, hD⟩ := hC a ha b hb hab
  change Real.log ‖sourceTMSVOutputPT (C b) n hn‖ ≤
    Real.log ‖sourceTMSVOutputPT (C a) n hn‖
  rw [hD]
  exact source_tmsv_log_postprocessing D (C a) n hn

/-- Strict growth alone suffices: no earlier EB time is required. -/
theorem source_tmsv_log_growth_not_cpDivisibleOn {I : Set ℝ}
    (C : ℝ → FockChannel ℕ ℕ) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I)
    (hab : a ≤ b) (n : ℝ) (hn : 0 < n)
    (hg : Real.log ‖sourceTMSVOutputPT (C a) n hn‖ <
      Real.log ‖sourceTMSVOutputPT (C b) n hn‖) : ¬IsCPDivisibleOn I C := by
  intro hC
  exact (not_lt_of_ge
    (source_tmsv_log_antitoneOn_of_cpDivisibleOn C hC n hn ha hb hab)) hg

/-- An exact zero persists on the physical domain, without a PPT converse. -/
theorem source_tmsv_log_zero_persistent_on {I : Set ℝ}
    (C : ℝ → FockChannel ℕ ℕ) (hC : IsCPDivisibleOn I C)
    {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a ≤ b)
    (n : ℝ) (hn : 0 < n) (hz : Real.log ‖sourceTMSVOutputPT (C a) n hn‖ = 0) :
    Real.log ‖sourceTMSVOutputPT (C b) n hn‖ = 0 := by
  obtain ⟨D, hD⟩ := hC a ha b hb hab
  rw [hD]
  exact source_tmsv_log_zero_postprocessing D (C a) n hn hz

/-- Finite-turn domain: precisely times at or after the preparation surface. -/
theorem finite_turn_growth_not_cpDivisibleOn
    (C : ℝ → FockChannel ℕ ℕ) (preparation a b : ℝ)
    (ha : preparation ≤ a) (hab : a ≤ b) (n : ℝ) (hn : 0 < n)
    (hg : Real.log ‖sourceTMSVOutputPT (C a) n hn‖ <
      Real.log ‖sourceTMSVOutputPT (C b) n hn‖) :
    ¬IsCPDivisibleOn (Set.Ici preparation) C :=
  source_tmsv_log_growth_not_cpDivisibleOn C ha (ha.trans hab) hab n hn hg

/-- A genuine actual-map semigroup on nonnegative times is CP divisible there.
The hypothesis is equality of the full channels, not merely of X,Y matrices. -/
theorem cpDivisibleOn_nonneg_of_actual_semigroup {ι : Type}
    (C : ℝ → FockChannel ι ι)
    (hcomp : ∀ a h : ℝ, 0 ≤ a → 0 ≤ h → C (a+h) = (C h).comp (C a)) :
    IsCPDivisibleOn (Set.Ici 0) C := by
  intro a ha b _ hab
  refine ⟨C (b-a), ?_⟩
  have h := hcomp a (b-a) ha (sub_nonneg.mpr hab)
  have hadd : a + (b-a) = b := by ring
  simpa only [hadd] using h

/-- QSI-ready no-revival conclusion, conditional on its ACTUAL semigroup law. -/
theorem source_tmsv_log_antitoneOn_of_actual_semigroup
    (C : ℝ → FockChannel ℕ ℕ)
    (hcomp : ∀ a h : ℝ, 0 ≤ a → 0 ≤ h → C (a+h) = (C h).comp (C a))
    (n : ℝ) (hn : 0 < n) :
    AntitoneOn (fun t => Real.log ‖sourceTMSVOutputPT (C t) n hn‖) (Set.Ici 0) :=
  source_tmsv_log_antitoneOn_of_cpDivisibleOn C
    (cpDivisibleOn_nonneg_of_actual_semigroup C hcomp) n hn

end Mukanov.Bosonic.FockChannel

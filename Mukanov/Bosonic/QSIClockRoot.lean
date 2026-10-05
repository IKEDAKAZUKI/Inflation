import Mukanov.Bosonic.QSIExactClocks
import Mukanov.QSI.StochasticAccuracy

/-! The existing unique source matrix crossing is returned to actual EB and
its extended first time on the original channel. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder ENNReal
namespace Mukanov.Bosonic

theorem qsi_actual_eb_iff_after_root (mu a b c T N : ℝ)
    (hCP : (qsiInfinitesimalCP (qsiDiffusionMatrix a b c)).PosSemidef)
    (hT : 0 < T) (hz : qsiEBWitness mu a b c T=0) (hN : 0 ≤ N) :
    (qsiImplementedChannel mu N (qsiDiffusionMatrix a b c)
      (qsiDiffusionMatrix_isSymm a b c) hN hCP).IsEntanglementBreaking ↔ T ≤ N := by
  rw [qsi_actual_eb_iff_witness,qsiEBWitness_eq]
  exact by simpa only [not_lt] using
    not_congr (qsiEBWitness_pos_iff_before hCP hT hz hN)

theorem qsi_actual_clock_of_root (mu a b c T : ℝ)
    (hCP : (qsiInfinitesimalCP (qsiDiffusionMatrix a b c)).PosSemidef)
    (hT : 0 < T) (hz : qsiEBWitness mu a b c T=0) :
    qsiActualEBClock mu (qsiDiffusionMatrix a b c) (qsiDiffusionMatrix_isSymm a b c) hCP =
      ENNReal.ofReal T := by
  apply physical_event_clock_of_upper_ray hT.le
  intro N hN
  rw [qsi_physical_family_nonneg mu N _ _ hCP hN]
  exact qsi_actual_eb_iff_after_root mu a b c T N hCP hT hz hN

/-- Existence follows from the original light-field drift and microscopic CP. -/
theorem qsi_actual_finite_transition (mu a b c : ℝ) (hm : 0 < mu) (hl : mu < 3/2)
    (hCP : (qsiInfinitesimalCP (qsiDiffusionMatrix a b c)).PosSemidef) :
    ∃ T > 0, qsiEBWitness mu a b c T=0 ∧
      qsiActualEBClock mu (qsiDiffusionMatrix a b c) (qsiDiffusionMatrix_isSymm a b c) hCP =
        ENNReal.ofReal T ∧
      (∀ N (hN : 0 ≤ N),
        (qsiImplementedChannel mu N (qsiDiffusionMatrix a b c)
          (qsiDiffusionMatrix_isSymm a b c) hN hCP).IsEntanglementBreaking ↔ T ≤ N) := by
  obtain ⟨T,hT,hz⟩ := qsi_gaussian_threshold_crossing hm hl hCP
  exact ⟨T,hT,hz,qsi_actual_clock_of_root mu a b c T hCP hT hz,
    fun N hN => qsi_actual_eb_iff_after_root mu a b c T N hCP hT hz hN⟩

end Mukanov.Bosonic

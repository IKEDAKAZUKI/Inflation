import Mukanov.Bosonic.QSIEntanglementBreaking

/-! Equality of physical event sets and their extended infima. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder ENNReal
namespace Mukanov.Bosonic

def physicalEventSet (p : ℝ → Prop) : Set ℝ := {N | 0 ≤ N ∧ p N}
def physicalEventClock (p : ℝ → Prop) : ℝ≥0∞ := sInf (ENNReal.ofReal '' physicalEventSet p)

lemma physical_event_set_congr {p q : ℝ → Prop} (h : ∀ N, 0 ≤ N → (p N ↔ q N)) :
    physicalEventSet p=physicalEventSet q := by
  ext N
  exact and_congr_right (h N)

lemma physical_event_clock_congr {p q : ℝ → Prop} (h : ∀ N, 0 ≤ N → (p N ↔ q N)) :
    physicalEventClock p=physicalEventClock q := by
  rw [physicalEventClock,physical_event_set_congr h]
  rfl

@[simp] theorem physical_empty_event_clock : physicalEventClock (fun _ => False)=⊤ := by
  simp [physicalEventClock,physicalEventSet]

theorem physical_initial_event_clock {p : ℝ → Prop} (h : p 0) : physicalEventClock p=0 := by
  apply le_antisymm _ bot_le
  have hm : (0 : ℝ≥0∞) ∈ ENNReal.ofReal '' physicalEventSet p :=
    ⟨0,⟨le_refl _,h⟩,ENNReal.ofReal_zero⟩
  exact sInf_le hm

theorem physical_event_clock_of_upper_ray {p : ℝ → Prop} {T : ℝ} (hT : 0 ≤ T)
    (h : ∀ N, 0 ≤ N → (p N ↔ T ≤ N)) : physicalEventClock p=ENNReal.ofReal T := by
  apply le_antisymm
  · exact sInf_le ⟨T,⟨hT,(h T hT).mpr (le_refl _)⟩,rfl⟩
  · apply le_sInf
    rintro a ⟨N,⟨hN,hp⟩,rfl⟩
    exact ENNReal.ofReal_le_ofReal ((h N hN).mp hp)

def qsiActualEBClock (mu : ℝ) (D : Mat2) (hD : D.IsSymm)
    (hCP : (qsiInfinitesimalCP D).PosSemidef) : ℝ≥0∞ :=
  physicalEventClock (fun N => (qsiPhysicalFamily mu D hD hCP N).IsEntanglementBreaking)

def qsiExactSourceZeroClock (mu : ℝ) (D : Mat2) (hD : D.IsSymm)
    (hCP : (qsiInfinitesimalCP D).PosSemidef) (n : ℝ) (hn : 0 < n) : ℝ≥0∞ :=
  physicalEventClock (fun N => Real.log ‖(qsiPhysicalFamily mu D hD hCP N).sourceTMSVOutputPT n hn‖=0)

def qsiEnergyExactZeroClock (mu : ℝ) (D : Mat2) (hD : D.IsSymm) (hm : 0 < mu)
    (hCP : (qsiInfinitesimalCP D).PosSemidef) (n : ℝ) (hn : 0 < n) : ℝ≥0∞ :=
  physicalEventClock (fun N => Real.log ‖(qsiEnergyPhysicalFamily mu D hD hm hCP N).sourceTMSVOutputPT n hn‖=0)

theorem qsi_raw_exact_zero_time_set (mu : ℝ) (D : Mat2) (hD : D.IsSymm)
    (hCP : (qsiInfinitesimalCP D).PosSemidef) (n : ℝ) (hn : 0 < n) :
    {N : ℝ | 0 ≤ N ∧ Real.log ‖(qsiPhysicalFamily mu D hD hCP N).sourceTMSVOutputPT n hn‖=0} =
      {N : ℝ | 0 ≤ N ∧ (qsiPhysicalFamily mu D hD hCP N).IsEntanglementBreaking} := by
  apply physical_event_set_congr
  intro N hN
  rw [qsi_physical_family_nonneg mu N D hD hCP hN]
  exact qsi_actual_log_zero_iff_eb mu N D hD hN hCP n hn

theorem qsi_energy_exact_zero_time_set (mu : ℝ) (D : Mat2) (hD : D.IsSymm) (hm : 0 < mu)
    (hCP : (qsiInfinitesimalCP D).PosSemidef) (n : ℝ) (hn : 0 < n) :
    {N : ℝ | 0 ≤ N ∧ Real.log ‖(qsiEnergyPhysicalFamily mu D hD hm hCP N).sourceTMSVOutputPT n hn‖=0} =
      {N : ℝ | 0 ≤ N ∧ (qsiPhysicalFamily mu D hD hCP N).IsEntanglementBreaking} := by
  apply physical_event_set_congr
  intro N hN
  rw [qsi_energy_physical_nonneg mu N D hD hm hCP hN,
    qsi_physical_family_nonneg mu N D hD hCP hN]
  exact qsi_energy_log_zero_iff_raw_eb mu N D hD hm hN hCP n hn

/-- No finite transition time or nonempty event is assumed. -/
theorem qsi_exact_zero_clocks_equal (mu : ℝ) (D : Mat2) (hD : D.IsSymm) (hm : 0 < mu)
    (hCP : (qsiInfinitesimalCP D).PosSemidef) (n : ℝ) (hn : 0 < n) :
    qsiExactSourceZeroClock mu D hD hCP n hn = qsiActualEBClock mu D hD hCP ∧
      qsiEnergyExactZeroClock mu D hD hm hCP n hn = qsiActualEBClock mu D hD hCP := by
  constructor
  · exact congrArg (fun S : Set ℝ => sInf (ENNReal.ofReal '' S))
      (qsi_raw_exact_zero_time_set mu D hD hCP n hn)
  · exact congrArg (fun S : Set ℝ => sInf (ENNReal.ofReal '' S))
      (qsi_energy_exact_zero_time_set mu D hD hm hCP n hn)

theorem qsi_original_matrix_clock_eq_actual (mu : ℝ) (D : Mat2) (hD : D.IsSymm)
    (hCP : (qsiInfinitesimalCP D).PosSemidef) :
    physicalEventClock (fun N => (qsiPatchGaussianData mu N D hD).GaussianEBScalar) =
      qsiActualEBClock mu D hD hCP := by
  apply physical_event_clock_congr
  intro N hN
  rw [qsi_physical_family_nonneg mu N D hD hCP hN]
  exact (qsi_actual_eb_iff_threshold mu N D hD hN hCP).symm

end Mukanov.Bosonic

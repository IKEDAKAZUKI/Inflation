import Mukanov.Bosonic.QSIImplementedChannel
import Mukanov.Bosonic.PhysicalTimeDivisibility
import Mukanov.Bosonic.TMSVCharacteristic

/-! Physical nonnegative-time consequences for the same constructed anisotropic
QSI channel and the same actual finite-energy TMSV partial transpose. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open scoped ComplexOrder
namespace Mukanov.Bosonic
open FockTraceClass

/-- Total indexing convenience. The dynamical theorems concern N>=0 only. -/
def qsiPhysicalFamily (mu : ℝ) (D : Mat2) (hD : D.IsSymm)
    (hCP : (qsiInfinitesimalCP D).PosSemidef) (N : ℝ) : FockChannel ℕ ℕ :=
  if hN : 0 ≤ N then qsiImplementedChannel mu N D hD hN hCP else FockChannel.identity ℕ

lemma qsi_physical_family_nonneg (mu N : ℝ) (D : Mat2) (hD : D.IsSymm)
    (hCP : (qsiInfinitesimalCP D).PosSemidef) (hN : 0 ≤ N) :
    qsiPhysicalFamily mu D hD hCP N = qsiImplementedChannel mu N D hD hN hCP := by
  simp only [qsiPhysicalFamily,dif_pos hN]

lemma qsi_physical_family_semigroup (mu : ℝ) (D : Mat2) (hD : D.IsSymm)
    (hCP : (qsiInfinitesimalCP D).PosSemidef) (N h : ℝ) (hN : 0 ≤ N) (hh : 0 ≤ h) :
    qsiPhysicalFamily mu D hD hCP (N+h) =
      (qsiPhysicalFamily mu D hD hCP h).comp (qsiPhysicalFamily mu D hD hCP N) := by
  rw [qsi_physical_family_nonneg mu (N+h) D hD hCP (add_nonneg hN hh),
    qsi_physical_family_nonneg mu N D hD hCP hN,qsi_physical_family_nonneg mu h D hD hCP hh]
  exact qsi_implemented_semigroup mu N h D hD hN hh hCP

/-- Actual intermediate channel C_(b-a), for every pair of physical times. -/
theorem qsi_implemented_cp_divisible (mu : ℝ) (D : Mat2) (hD : D.IsSymm)
    (hCP : (qsiInfinitesimalCP D).PosSemidef) :
    FockChannel.IsCPDivisibleOn (Set.Ici 0) (qsiPhysicalFamily mu D hD hCP) :=
  FockChannel.cpDivisibleOn_nonneg_of_actual_semigroup _ (qsi_physical_family_semigroup mu D hD hCP)

/-- No supplied semigroup or output-moment premise remains in the QSI diagnostic. -/
theorem qsi_implemented_tmsv_log_antitone (mu : ℝ) (D : Mat2) (hD : D.IsSymm)
    (hCP : (qsiInfinitesimalCP D).PosSemidef) (n : ℝ) (hn : 0 < n) :
    AntitoneOn (fun N => Real.log ‖(qsiPhysicalFamily mu D hD hCP N).sourceTMSVOutputPT n hn‖) (Set.Ici 0) :=
  FockChannel.source_tmsv_log_antitoneOn_of_cpDivisibleOn _
    (qsi_implemented_cp_divisible mu D hD hCP) n hn

/-- An exact zero persists for this same actual output and preparation. -/
theorem qsi_implemented_tmsv_zero_persistent (mu a b : ℝ) (D : Mat2) (hD : D.IsSymm)
    (hCP : (qsiInfinitesimalCP D).PosSemidef) (ha : 0 ≤ a) (hab : a ≤ b)
    (n : ℝ) (hn : 0 < n)
    (hz : Real.log ‖(qsiPhysicalFamily mu D hD hCP a).sourceTMSVOutputPT n hn‖=0) :
    Real.log ‖(qsiPhysicalFamily mu D hD hCP b).sourceTMSVOutputPT n hn‖=0 :=
  FockChannel.source_tmsv_log_zero_persistent_on _
    (qsi_implemented_cp_divisible mu D hD hCP) ha (ha.trans hab) hab n hn hz

end Mukanov.Bosonic

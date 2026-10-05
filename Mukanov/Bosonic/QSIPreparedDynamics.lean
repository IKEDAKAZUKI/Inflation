import Mukanov.Bosonic.QSIEnergyOutput
import Mukanov.Bosonic.UnitaryChannelInverse

/-! Raw evolution acts after the once-prepared Hamiltonian input.
The zero endpoint is preparation. EB equivalence uses its actual inverse. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder
namespace Mukanov.Bosonic
open FockTraceClass

theorem qsi_energy_input_zero (mu : ℝ) (D : Mat2) (hD : D.IsSymm)
    (hm : 0 < mu) (hCP : (qsiInfinitesimalCP D).PosSemidef) :
    qsiEnergyInputChannel mu 0 D hD hm (by norm_num) hCP = qsiEnergyPreparation mu hm := by
  rw [qsiEnergyInputChannel,qsi_implemented_zero,channel_identity_comp]

theorem qsi_energy_input_cocycle (mu N h : ℝ) (D : Mat2) (hD : D.IsSymm)
    (hm : 0 < mu) (hN : 0 ≤ N) (hh : 0 ≤ h)
    (hCP : (qsiInfinitesimalCP D).PosSemidef) :
    qsiEnergyInputChannel mu (N+h) D hD hm (add_nonneg hN hh) hCP =
      (qsiImplementedChannel mu h D hD hh hCP).comp
        (qsiEnergyInputChannel mu N D hD hm hN hCP) := by
  change (qsiImplementedChannel mu (N+h) D hD (add_nonneg hN hh) hCP).comp
    (qsiEnergyPreparation mu hm) = _
  rw [qsi_implemented_semigroup mu N h D hD hN hh hCP]
  exact channel_comp_assoc _ _ _

theorem qsi_energy_input_reference_cocycle (mu N h : ℝ) (D : Mat2) (hD : D.IsSymm)
    (hm : 0 < mu) (hN : 0 ≤ N) (hh : 0 ≤ h)
    (hCP : (qsiInfinitesimalCP D).PosSemidef) (kappa : Type)
    (T : FockTraceClass (ℕ × kappa)) :
    (qsiEnergyInputChannel mu (N+h) D hD hm (add_nonneg hN hh) hCP).tensor kappa T =
      (qsiImplementedChannel mu h D hD hh hCP).tensor kappa
        ((qsiEnergyInputChannel mu N D hD hm hN hCP).tensor kappa T) :=
  congrArg (fun C : FockChannel ℕ ℕ => C.tensor kappa T)
    (qsi_energy_input_cocycle mu N h D hD hm hN hh hCP)

theorem qsi_energy_input_eb_iff (mu N : ℝ) (D : Mat2) (hD : D.IsSymm)
    (hm : 0 < mu) (hN : 0 ≤ N) (hCP : (qsiInfinitesimalCP D).PosSemidef) :
    (qsiEnergyInputChannel mu N D hD hm hN hCP).IsEntanglementBreaking ↔
      (qsiImplementedChannel mu N D hD hN hCP).IsEntanglementBreaking :=
  eb_iff_unitary_preparation _ (symplecticOneUnitary (qsiHamiltonianScale mu)
    (qsi_hamiltonian_scale_det mu hm))

theorem cp_divisible_fixed_preparation {I : Set ℝ} (C : ℝ → FockChannel ℕ ℕ)
    (P : FockChannel ℕ ℕ) (hC : FockChannel.IsCPDivisibleOn I C) :
    FockChannel.IsCPDivisibleOn I (fun N => (C N).comp P) := by
  intro a ha b hb hab
  obtain ⟨D,hD⟩ := hC a ha b hb hab
  refine ⟨D,?_⟩
  change (C b).comp P = D.comp ((C a).comp P)
  rw [hD,channel_comp_assoc]

def qsiEnergyPhysicalFamily (mu : ℝ) (D : Mat2) (hD : D.IsSymm) (hm : 0 < mu)
    (hCP : (qsiInfinitesimalCP D).PosSemidef) (N : ℝ) : FockChannel ℕ ℕ :=
  (qsiPhysicalFamily mu D hD hCP N).comp (qsiEnergyPreparation mu hm)

lemma qsi_energy_physical_nonneg (mu N : ℝ) (D : Mat2) (hD : D.IsSymm)
    (hm : 0 < mu) (hCP : (qsiInfinitesimalCP D).PosSemidef) (hN : 0 ≤ N) :
    qsiEnergyPhysicalFamily mu D hD hm hCP N = qsiEnergyInputChannel mu N D hD hm hN hCP := by
  rw [qsiEnergyPhysicalFamily,qsi_physical_family_nonneg mu N D hD hCP hN]
  rfl

theorem qsi_energy_physical_cp_divisible (mu : ℝ) (D : Mat2) (hD : D.IsSymm)
    (hm : 0 < mu) (hCP : (qsiInfinitesimalCP D).PosSemidef) :
    FockChannel.IsCPDivisibleOn (Set.Ici 0) (qsiEnergyPhysicalFamily mu D hD hm hCP) :=
  cp_divisible_fixed_preparation _ _ (qsi_implemented_cp_divisible mu D hD hCP)

theorem qsi_energy_source_log_antitone (mu : ℝ) (D : Mat2) (hD : D.IsSymm)
    (hm : 0 < mu) (hCP : (qsiInfinitesimalCP D).PosSemidef) (n : ℝ) (hn : 0 < n) :
    AntitoneOn (fun N => Real.log ‖(qsiEnergyPhysicalFamily mu D hD hm hCP N).sourceTMSVOutputPT n hn‖)
      (Set.Ici 0) :=
  FockChannel.source_tmsv_log_antitoneOn_of_cpDivisibleOn _
    (qsi_energy_physical_cp_divisible mu D hD hm hCP) n hn

theorem qsi_energy_eb_time_set (mu : ℝ) (D : Mat2) (hD : D.IsSymm)
    (hm : 0 < mu) (hCP : (qsiInfinitesimalCP D).PosSemidef) :
    {N : ℝ | 0 ≤ N ∧ (qsiEnergyPhysicalFamily mu D hD hm hCP N).IsEntanglementBreaking} =
      {N : ℝ | 0 ≤ N ∧ (qsiPhysicalFamily mu D hD hCP N).IsEntanglementBreaking} := by
  ext N
  simp only [Set.mem_setOf_eq,qsiEnergyPhysicalFamily,qsiEnergyPreparation,symplecticOneChannel,
    eb_iff_unitary_preparation]

end Mukanov.Bosonic

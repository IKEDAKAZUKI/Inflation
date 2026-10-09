import Mukanov.Bosonic.InvertibleGaussianEB
import Mukanov.Bosonic.QSIPreparedDynamics

/-! Original anisotropic QSI EB and exact-zero equivalence, with the same
actual raw map, Hamiltonian preparation and finite-energy source outputs. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder
namespace Mukanov.Bosonic
open FockTraceClass

theorem qsi_actual_eb_of_threshold (mu N : ℝ) (D : Mat2) (hD : D.IsSymm)
    (hN : 0 ≤ N) (hCP : (qsiInfinitesimalCP D).PosSemidef)
    (hy : (qsiPatchGaussianData mu N D hD).GaussianEBScalar) :
    (qsiImplementedChannel mu N D hD hN hCP).IsEntanglementBreaking := by
  apply actual_gaussian_eb_of_invertible_threshold _ (qsiXMatrix mu N) (qsiNoise mu N D)
    (qsi_implemented_weyl mu N D hD hN hCP)
    (GaussianChannel1.physical_implies_noisePSD (⟨qsiPatchGaussianData mu N D hD⟩ : GaussianChannel1)
      (qsiPatchGaussianData_cp mu N D hD hN hCP))
    (qsiXMatrix_det_pos mu N).ne'
  exact hy

/-- The scalar threshold is now equivalent to operator-level all-reference EB. -/
theorem qsi_actual_eb_iff_threshold (mu N : ℝ) (D : Mat2) (hD : D.IsSymm)
    (hN : 0 ≤ N) (hCP : (qsiInfinitesimalCP D).PosSemidef) :
    (qsiImplementedChannel mu N D hD hN hCP).IsEntanglementBreaking ↔
      (qsiPatchGaussianData mu N D hD).GaussianEBScalar := by
  constructor
  · intro heb
    exact qsi_original_zero_implies_threshold mu N D hD hN hCP 1 (by norm_num)
      ((qsiImplementedChannel mu N D hD hN hCP).eb_source_tmsv_log_zero heb 1 (by norm_num))
  · exact qsi_actual_eb_of_threshold mu N D hD hN hCP

theorem qsi_actual_eb_iff_witness (mu N : ℝ) (D : Mat2) (hD : D.IsSymm)
    (hN : 0 ≤ N) (hCP : (qsiInfinitesimalCP D).PosSemidef) :
    (qsiImplementedChannel mu N D hD hN hCP).IsEntanglementBreaking ↔
      gaussianWitness (qsiPatchGaussianData mu N D hD) ≤ 0 :=
  (qsi_actual_eb_iff_threshold mu N D hD hN hCP).trans
    (physical_gaussianEB_iff_witness_nonpos (⟨qsiPatchGaussianData mu N D hD⟩ : GaussianChannel1)
      (qsiPatchGaussianData_cp mu N D hD hN hCP))

/-- Every fixed finite n>0 detects the same exact EB set. -/
theorem qsi_actual_log_zero_iff_eb (mu N : ℝ) (D : Mat2) (hD : D.IsSymm)
    (hN : 0 ≤ N) (hCP : (qsiInfinitesimalCP D).PosSemidef) (n : ℝ) (hn : 0 < n) :
    Real.log ‖(qsiImplementedChannel mu N D hD hN hCP).sourceTMSVOutputPT n hn‖=0 ↔
      (qsiImplementedChannel mu N D hD hN hCP).IsEntanglementBreaking := by
  constructor
  · intro hz
    exact qsi_actual_eb_of_threshold mu N D hD hN hCP
      (qsi_original_zero_implies_threshold mu N D hD hN hCP n hn hz)
  · intro heb
    exact (qsiImplementedChannel mu N D hD hN hCP).eb_source_tmsv_log_zero heb n hn

/-- Original Hamiltonian-normalized input, with raw dynamics unchanged. -/
theorem qsi_energy_log_zero_iff_raw_eb (mu N : ℝ) (D : Mat2) (hD : D.IsSymm)
    (hm : 0 < mu) (hN : 0 ≤ N) (hCP : (qsiInfinitesimalCP D).PosSemidef) (n : ℝ) (hn : 0 < n) :
    Real.log ‖(qsiEnergyInputChannel mu N D hD hm hN hCP).sourceTMSVOutputPT n hn‖=0 ↔
      (qsiImplementedChannel mu N D hD hN hCP).IsEntanglementBreaking := by
  constructor
  · intro hz
    apply qsi_actual_eb_of_threshold mu N D hD hN hCP
    by_contra hs
    have hw := (physical_not_gaussianEB_iff_witness_pos
      (⟨qsiPatchGaussianData mu N D hD⟩ : GaussianChannel1)
      (qsiPatchGaussianData_cp mu N D hD hN hCP)).mp hs
    have hl := qsi_energy_source_log_positive mu N D hD hm hN hCP n hn hw
    rw [hz] at hl
    exact lt_irrefl 0 hl
  · intro heb
    have hp := (qsi_energy_input_eb_iff mu N D hD hm hN hCP).mpr heb
    exact (qsiEnergyInputChannel mu N D hD hm hN hCP).eb_source_tmsv_log_zero hp n hn

/-- Zero time remains the original identity and has strictly positive source diagnostic. -/
theorem qsi_zero_time_source_log_positive (mu : ℝ) (D : Mat2) (hD : D.IsSymm)
    (hCP : (qsiInfinitesimalCP D).PosSemidef) (n : ℝ) (hn : 0 < n) :
    0 < Real.log ‖(qsiImplementedChannel mu 0 D hD (by norm_num) hCP).sourceTMSVOutputPT n hn‖ := by
  apply qsi_original_source_log_positive mu 0 D hD (by norm_num) hCP n hn
  norm_num [gaussianWitness,OneModeGaussianData.tau,Mat2.det,qsiPatchGaussianData,qsiXMatrix]

end Mukanov.Bosonic

import Mukanov.Bosonic.QSIEnergyPreparation
import Mukanov.Bosonic.QSIOriginalOutput

/-! The original physical QSI channel acts on the energy-normalized preparation.
Only the INPUT preparation is changed from normalized z to physical Q,P. This
prepared-source family is not asserted to have the raw QSI semigroup law. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder
namespace Mukanov.Bosonic
open FockTraceClass

/-- Actual original channel applied after the manuscript's fixed input preparation. -/
def qsiEnergyInputChannel (mu N : ℝ) (D : Mat2) (hD : D.IsSymm) (hm : 0 < mu)
    (hN : 0 ≤ N) (hCP : (qsiInfinitesimalCP D).PosSemidef) : FockChannel ℕ ℕ :=
  (qsiImplementedChannel mu N D hD hN hCP).comp (qsiEnergyPreparation mu hm)

/-- The source response is X*S_H, with the unchanged original Y. -/
def qsiEnergyInputData (mu N : ℝ) (D : Mat2) (hD : D.IsSymm) : OneModeGaussianData where
  X := qsiXMatrix mu N * qsiHamiltonianScale mu
  Y := qsiNoise mu N D
  y_symm := qsiNoise_isSymm mu N D hD

/-- Literal equality with the original raw channel acting on the prepared density. -/
theorem qsi_energy_input_same_output (mu N : ℝ) (D : Mat2) (hD : D.IsSymm) (hm : 0 < mu)
    (hN : 0 ≤ N) (hCP : (qsiInfinitesimalCP D).PosSemidef) (n : ℝ) (hn : 0 < n) :
    (qsiEnergyInputChannel mu N D hD hm hN hCP).sourceTMSVOutput n hn =
      (qsiImplementedChannel mu N D hD hN hCP).tensor ℕ (ofDensity (qsiEnergyPreparedInput mu hm n hn)) := rfl

/-- General mixed-input law after the fixed Hamiltonian preparation. -/
theorem qsi_energy_input_moment_law (mu N : ℝ) (D : Mat2) (hD : D.IsSymm) (hm : 0 < mu)
    (hN : 0 ≤ N) (hCP : (qsiInfinitesimalCP D).PosSemidef) :
    HasJointMomentLaw (qsiEnergyInputChannel mu N D hD hm hN hCP)
      (qsiEnergyInputData mu N D hD).X (qsiEnergyInputData mu N D hD).Y := by
  have h := joint_moment_law_comp _ _ _ _ _ _
    (symplectic_one_moment_law _ (qsi_hamiltonian_scale_det mu hm))
    (qsi_implemented_moment_law mu N D hD hN hCP)
  simpa only [Matrix.mul_zero,Matrix.zero_mul,add_zero,qsiEnergyInputChannel,qsiEnergyPreparation,
    qsiEnergyInputData] using h

/-- Same physical source and original input-energy convention, with derived output moments. -/
theorem qsi_energy_source_moments (mu N : ℝ) (D : Mat2) (hD : D.IsSymm) (hm : 0 < mu)
    (hN : 0 ≤ N) (hCP : (qsiInfinitesimalCP D).PosSemidef) (n : ℝ) (hn : 0 < n) :
    HasFiniteFockEnergy ((qsiEnergyInputChannel mu N D hD hm hN hCP).sourceTMSVOutput n hn).val ∧
      HasFockCovariance ((qsiEnergyInputChannel mu N D hD hm hN hCP).sourceTMSVOutput n hn).val
        0 (tmsvOutputCovariance (qsiEnergyInputData mu N D hD) n) :=
  channel_moment_law_source _ _ (qsi_energy_input_moment_law mu N D hD hm hN hCP) n hn

/-- Hamiltonian input rescaling preserves the original polynomial entanglement witness. -/
theorem qsi_energy_input_witness (mu N : ℝ) (D : Mat2) (hD : D.IsSymm) (hm : 0 < mu) :
    gaussianWitness (qsiEnergyInputData mu N D hD) = gaussianWitness (qsiPatchGaussianData mu N D hD) := by
  simp only [gaussianWitness,OneModeGaussianData.tau,Mat2.det,qsiEnergyInputData,
    qsiPatchGaussianData,Matrix.det_mul,qsi_hamiltonian_scale_det mu hm,mul_one]

/-- A finite n excitation in the original Hamiltonian detects actual output NPT. -/
theorem qsi_energy_source_npt (mu N : ℝ) (D : Mat2) (hD : D.IsSymm) (hm : 0 < mu)
    (hN : 0 ≤ N) (hCP : (qsiInfinitesimalCP D).PosSemidef) (n : ℝ) (hn : 0 < n)
    (hw : 0 < gaussianWitness (qsiPatchGaussianData mu N D hD)) :
    ¬ 0 ≤ ((qsiEnergyInputChannel mu N D hD hm hN hCP).sourceTMSVOutputPT n hn).val := by
  have hw' : 0 < gaussianWitness (qsiEnergyInputData mu N D hD) := by
    rw [qsi_energy_input_witness mu N D hD hm]
    exact hw
  exact channel_source_npt_of_moment_law _ (qsiEnergyInputData mu N D hD)
    (qsi_energy_input_moment_law mu N D hD hm hN hCP) n hn hw'


theorem qsi_energy_source_log_positive (mu N : ℝ) (D : Mat2) (hD : D.IsSymm) (hm : 0 < mu)
    (hN : 0 ≤ N) (hCP : (qsiInfinitesimalCP D).PosSemidef) (n : ℝ) (hn : 0 < n)
    (hw : 0 < gaussianWitness (qsiPatchGaussianData mu N D hD)) :
    0 < Real.log ‖(qsiEnergyInputChannel mu N D hD hm hN hCP).sourceTMSVOutputPT n hn‖ :=
  channel_source_log_positive_of_npt _ n hn
    (qsi_energy_source_npt mu N D hD hm hN hCP n hn hw)

end Mukanov.Bosonic

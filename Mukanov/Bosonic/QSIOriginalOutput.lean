import Mukanov.Bosonic.QSIImplementedMoments
import Mukanov.Bosonic.ChannelSourceMoments
import Mukanov.Bosonic.QSIImplementedDiagnostics
import Mukanov.Bosonic.ChannelSourceWitness

/-! The SAME original anisotropic QSI channel, source TMSV and trace-class PT.
Output finite energy and the original covariance are conclusions from the
microscopic model. No implementer, factorization, Weyl law or output moment
assumption occurs in the final source theorems. EB sufficiency is separate. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder
namespace Mukanov.Bosonic
open FockTraceClass

/-- Original QSI source output with a derived domain and all original covariance entries. -/
theorem qsi_original_source_moments (mu N : ℝ) (D : Mat2) (hD : D.IsSymm)
    (hN : 0 ≤ N) (hCP : (qsiInfinitesimalCP D).PosSemidef) (n : ℝ) (hn : 0 < n) :
    HasFiniteFockEnergy ((qsiImplementedChannel mu N D hD hN hCP).sourceTMSVOutput n hn).val ∧
      HasFockCovariance ((qsiImplementedChannel mu N D hD hN hCP).sourceTMSVOutput n hn).val
        0 (tmsvOutputCovariance (qsiPatchGaussianData mu N D hD) n) :=
  channel_moment_law_source _ (qsiPatchGaussianData mu N D hD)
    (qsi_implemented_moment_law mu N D hD hN hCP) n hn

/-- The original nonnegative spectral series with the same number-operator weight. -/
theorem qsi_original_source_energy (mu N : ℝ) (D : Mat2) (hD : D.IsSymm)
    (hN : 0 ≤ N) (hCP : (qsiInfinitesimalCP D).PosSemidef) (n : ℝ) (hn : 0 < n) :
    HasSum (fun p : ℕ × ℕ => ((p.1:ℝ)+(p.2:ℝ)+1) *
      fockDiagonal ((qsiImplementedChannel mu N D hD hN hCP).sourceTMSVOutput n hn).val p)
      ((∑ i : Fin 2 × Fin 2, tmsvOutputCovariance (qsiPatchGaussianData mu N D hD) n i i)/2) :=
  channel_source_spectral_energy _ (qsiPatchGaussianData mu N D hD)
    (qsi_implemented_moment_law mu N D hD hN hCP) n hn

/-- The old PPT necessity theorem now receives a constructed same-output covariance. -/
theorem qsi_original_source_positive_pt_threshold (mu N : ℝ) (D : Mat2) (hD : D.IsSymm)
    (hN : 0 ≤ N) (hCP : (qsiInfinitesimalCP D).PosSemidef) (n : ℝ) (hn : 0 < n)
    (hp : 0 ≤ ((qsiImplementedChannel mu N D hD hN hCP).sourceTMSVOutputPT n hn).val) :
    (qsiPatchGaussianData mu N D hD).GaussianEBScalar :=
  channel_source_positive_pt_threshold _ (⟨qsiPatchGaussianData mu N D hD⟩ : GaussianChannel1)
    (qsiPatchGaussianData_cp mu N D hD hN hCP)
    (qsi_implemented_moment_law mu N D hD hN hCP) n hn hp

/-- A positive original polynomial witness implies NPT of the constructed source output. -/
theorem qsi_original_source_npt (mu N : ℝ) (D : Mat2) (hD : D.IsSymm)
    (hN : 0 ≤ N) (hCP : (qsiInfinitesimalCP D).PosSemidef) (n : ℝ) (hn : 0 < n)
    (hw : 0 < gaussianWitness (qsiPatchGaussianData mu N D hD)) :
    ¬ 0 ≤ ((qsiImplementedChannel mu N D hD hN hCP).sourceTMSVOutputPT n hn).val :=
  channel_source_npt_of_moment_law _ (qsiPatchGaussianData mu N D hD)
    (qsi_implemented_moment_law mu N D hD hN hCP) n hn hw

/-- Positive actual logarithmic PT norm, derived with its original trace-class domain. -/
theorem qsi_original_source_log_positive (mu N : ℝ) (D : Mat2) (hD : D.IsSymm)
    (hN : 0 ≤ N) (hCP : (qsiInfinitesimalCP D).PosSemidef) (n : ℝ) (hn : 0 < n)
    (hw : 0 < gaussianWitness (qsiPatchGaussianData mu N D hD)) :
    0 < Real.log ‖(qsiImplementedChannel mu N D hD hN hCP).sourceTMSVOutputPT n hn‖ :=
  channel_source_log_positive_of_moment_law _ (qsiPatchGaussianData mu N D hD)
    (qsi_implemented_moment_law mu N D hD hN hCP) n hn hw

/-- The same original channel transmits entanglement when its witness is positive. -/
theorem qsi_original_not_eb_of_witness (mu N : ℝ) (D : Mat2) (hD : D.IsSymm)
    (hN : 0 ≤ N) (hCP : (qsiInfinitesimalCP D).PosSemidef)
    (hw : 0 < gaussianWitness (qsiPatchGaussianData mu N D hD)) :
    ¬ (qsiImplementedChannel mu N D hD hN hCP).IsEntanglementBreaking :=
  channel_not_eb_of_moment_witness _ (qsiPatchGaussianData mu N D hD)
    (qsi_implemented_moment_law mu N D hD hN hCP) hw

/-- Exact zero implies the original threshold; Gaussian EB sufficiency is still separate. -/
theorem qsi_original_zero_implies_threshold (mu N : ℝ) (D : Mat2) (hD : D.IsSymm)
    (hN : 0 ≤ N) (hCP : (qsiInfinitesimalCP D).PosSemidef) (n : ℝ) (hn : 0 < n)
    (hz : Real.log ‖(qsiImplementedChannel mu N D hD hN hCP).sourceTMSVOutputPT n hn‖ = 0) :
    (qsiPatchGaussianData mu N D hD).GaussianEBScalar :=
  channel_source_zero_implies_threshold _ (⟨qsiPatchGaussianData mu N D hD⟩ : GaussianChannel1)
    (qsiPatchGaussianData_cp mu N D hD hN hCP)
    (qsi_implemented_moment_law mu N D hD hN hCP) n hn hz

end Mukanov.Bosonic

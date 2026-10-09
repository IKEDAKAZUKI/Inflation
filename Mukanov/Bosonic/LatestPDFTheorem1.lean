import Mukanov.Bosonic.ActualPhaseConjugatingEB
import Mukanov.Bosonic.HamiltonianGaussianOutput
import Mukanov.Bosonic.OriginalNoiseSplitIntegral
import Mukanov.Bosonic.RankOneGaussianIntegral
import Mukanov.Bosonic.GaussianRetainedDilation

/-! The authoritative PDF, Theorem 1 (page 6) and the finite-positive-energy
equivalence (equation 36). EB keeps its operational all-reference meaning. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mukanov.Bosonic
open FockTraceClass MeasureTheory
open scoped ComplexOrder

/-- Theorem 1, including both zero-response and nonzero rank-one boundaries. -/
theorem latestPDF_theorem1 (C : FockChannel ℕ ℕ) (data : GaussianChannel1)
    (hC : ActualGaussianWeylLaw C data.X data.Y) (hCP : data.Physical)
    (ht : Matrix.det data.X≤0) : C.IsEntanglementBreaking :=
  actual_phase_conjugating_eb C data hC hCP ht

/-- Independent explicit all-input/all-reference statement of Theorem 1. -/
theorem latestPDF_theorem1_all_reference (C : FockChannel ℕ ℕ) (data : GaussianChannel1)
    (hC : ActualGaussianWeylLaw C data.X data.Y) (hCP : data.Physical)
    (ht : Matrix.det data.X≤0) :
    ∀ (κ : Type) (T : FockTraceClass (ℕ × κ)),IsDensity T → IsSeparable (C.tensor κ T) :=
  original_nonpositive_response_all_reference_separable C data hC hCP ht

/-- Equation 36 with a fixed arbitrary positive finite excitation, all ranks. -/
theorem latestPDF_finite_energy_equivalence (C : FockChannel ℕ ℕ) (data : GaussianChannel1)
    (hC : ActualGaussianWeylLaw C data.X data.Y) (hCP : data.Physical)
    (n : ℝ) (hn : 0<n) :
    C.IsEntanglementBreaking ↔ Real.log ‖C.sourceTMSVOutputPT n hn‖=0 :=
  (actual_gaussian_source_log_zero_iff_eb C data hC hCP n hn).symm

/-- The same test with the PDF's arbitrary positive reference Hamiltonian. -/
theorem latestPDF_positive_hamiltonian_equivalence (C : FockChannel ℕ ℕ) (data : GaussianChannel1)
    (hC : ActualGaussianWeylLaw C data.X data.Y) (hCP : data.Physical)
    (hS : Mat2) (hh : hS.PosDef) (n : ℝ) (hn : 0<n) :
    C.IsEntanglementBreaking ↔
      Real.log ‖(hamiltonianInputChannel C hS hh).sourceTMSVOutputPT n hn‖=0 :=
  (hamiltonian_source_log_zero_iff_eb C data hC hCP hS hh n hn).symm

/-- An exact all-complex-input measurement/preparation output at nonzero
response. Positivity, normalized weights and density preparation are exported
separately in LatestPDFCoreSpec. No Gaussian input restriction. -/
theorem latestPDF_measure_prepare_invertible (C : FockChannel ℕ ℕ) (X Y : Mat2)
    (hC : ActualGaussianWeylLaw C X Y) (hY : Y.PosSemidef)
    (ht : Matrix.det X ≠ 0) (hy : (1+|Matrix.det X|)/2≤Real.sqrt (Matrix.det Y))
    (T : FockTraceClass ℕ) :
    Integrable (fun p : ℝ × ℝ => originalSplitWeight X Y hY ht hy p T • originalSplitPrepared X Y hY hy p) ∧
      C.map T=∫ p : ℝ × ℝ,originalSplitWeight X Y hY ht hy p T • originalSplitPrepared X Y hY hy p :=
  actual_gaussian_original_split_integral C X Y hC hY ht hy T

/-- The sharp rank-one boundary uses its actual spectral measurement. -/
theorem latestPDF_measure_prepare_rank_one (C : FockChannel ℕ ℕ) (X Y : Mat2)
    (hC : ActualGaussianWeylLaw C X Y) (hd : Matrix.det X=0) (hX : X ≠ 0)
    (hY : Y.PosSemidef) (hy : 1/2≤Real.sqrt (Matrix.det Y)) (T : FockTraceClass ℕ) :
    Integrable (fun q : ℝ => rankOneMeasurementWeight X hd hX T q • rankOnePreparedState X Y hd hX hY hy q) ∧
      C.map T=∫ q : ℝ,rankOneMeasurementWeight X hd hX T q • rankOnePreparedState X Y hd hX hY hy q :=
  actual_rank_one_state_weighted_integral C X Y hC hd hX hY hy T

end Mukanov.Bosonic

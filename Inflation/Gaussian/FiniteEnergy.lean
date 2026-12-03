import Inflation.Bosonic.LogarithmicNegativity

/-! # Finite-energy spectral criterion

The spectral criterion relates the trace norm of the partial transpose to
the smallest symplectic frequency. Every fixed n > 0 is admitted, including
singular response and noise ranks and a positive input Hamiltonian.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open FockTraceClass

/-- Spectral logarithmic negativity and operational EB for the same output. -/
theorem finite_energy_spectral_criterion (C : FockChannel ℕ ℕ) (Phi : GaussianChannel1)
    (hC : ActualGaussianWeylLaw C Phi.X Phi.Y) (hCP : Phi.Physical)
    (n : ℝ) (hn : 0 < n) :
    (Real.log ‖C.sourceTMSVOutputPT n hn‖ =
      max 0 (-Real.log (2*Sp4.smallestSymplecticFrequency
        (referencePTCovariance (tmsvOutputCovariance Phi.toOneModeGaussianData n))))) ∧
    (C.IsEntanglementBreaking ↔ Real.log ‖C.sourceTMSVOutputPT n hn‖ = 0) :=
  ⟨actual_gaussian_source_log_negativity C Phi hC hCP n hn,
    (actual_gaussian_source_log_zero_iff_eb C Phi hC hCP n hn).symm⟩

/-- The same spectral criterion after positive-Hamiltonian input preparation. -/
theorem hamiltonian_energy_spectral_criterion (C : FockChannel ℕ ℕ) (Phi : GaussianChannel1)
    (hC : ActualGaussianWeylLaw C Phi.X Phi.Y) (hCP : Phi.Physical)
    (h : Mat2) (hh : h.PosDef) (n : ℝ) (hn : 0 < n) :
    (Real.log ‖(hamiltonianInputChannel C h hh).sourceTMSVOutputPT n hn‖ =
      max 0 (-Real.log (2*Sp4.smallestSymplecticFrequency
        (referencePTCovariance (tmsvOutputCovariance
          (hamiltonianInputGaussianData Phi h).toOneModeGaussianData n))))) ∧
    (C.IsEntanglementBreaking ↔
      Real.log ‖(hamiltonianInputChannel C h hh).sourceTMSVOutputPT n hn‖ = 0) :=
  ⟨actual_hamiltonian_source_log_negativity C Phi hC hCP h hh n hn,
    (hamiltonian_source_log_zero_iff_eb C Phi hC hCP h hh n hn).symm⟩

/-- The entanglement-breaking criterion for every fixed positive finite excitation. -/
theorem finite_energy_eb_iff (C : FockChannel ℕ ℕ) (data : GaussianChannel1)
    (hC : ActualGaussianWeylLaw C data.X data.Y) (hCP : data.Physical)
    (n : ℝ) (hn : 0 < n) :
    C.IsEntanglementBreaking ↔ Real.log ‖C.sourceTMSVOutputPT n hn‖ = 0 :=
  (finite_energy_spectral_criterion C data hC hCP n hn).2

/-- The entanglement-breaking criterion for an arbitrary positive input Hamiltonian. -/
theorem hamiltonian_energy_eb_iff (C : FockChannel ℕ ℕ) (data : GaussianChannel1)
    (hC : ActualGaussianWeylLaw C data.X data.Y) (hCP : data.Physical)
    (hS : Mat2) (hh : hS.PosDef) (n : ℝ) (hn : 0 < n) :
    C.IsEntanglementBreaking ↔
      Real.log ‖(hamiltonianInputChannel C hS hh).sourceTMSVOutputPT n hn‖ = 0 :=
  (hamiltonian_energy_spectral_criterion C data hC hCP hS hh n hn).2

end Inflation.Bosonic

import Inflation.Bosonic.HamiltonianPreparation
import Inflation.Bosonic.AllRankGaussianZero

/-! The same original Gaussian channel acts on the actually energy-prepared
source. Every response rank, determinant sign, and physical noise boundary
is retained. No original output-energy assumption is added. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder
namespace Inflation.Bosonic
open FockTraceClass

/-- Fixed physical preparation followed by the original channel. -/
def hamiltonianInputChannel (C : FockChannel ℕ ℕ) (h : Mat2) (hh : h.PosDef) : FockChannel ℕ ℕ :=
  C.comp (hamiltonianPreparation h hh)

def hamiltonianInputGaussianData (Phi : GaussianChannel1) (h : Mat2) : GaussianChannel1 where
  X := Phi.X * inputHamiltonianPreparationMatrix h
  Y := Phi.Y
  y_symm := Phi.y_symm

/-- Exact equality with the raw channel applied to the original prepared density. -/
theorem hamiltonian_input_same_output (C : FockChannel ℕ ℕ) (h : Mat2) (hh : h.PosDef)
    (n : ℝ) (hn : 0 < n) :
    (hamiltonianInputChannel C h hh).sourceTMSVOutput n hn =
      C.tensor ℕ (ofDensity (hamiltonianPreparedSource h hh n hn)) := rfl

/-- Actual preparation and its original Hilbert implementer determine the output law. -/
theorem hamiltonian_input_gaussian_weyl (C : FockChannel ℕ ℕ) (Phi : GaussianChannel1)
    (hC : ActualGaussianWeylLaw C Phi.X Phi.Y) (h : Mat2) (hh : h.PosDef) :
    ActualGaussianWeylLaw (hamiltonianInputChannel C h hh)
      (hamiltonianInputGaussianData Phi h).X (hamiltonianInputGaussianData Phi h).Y := by
  have hw := actual_gaussian_weyl_comp _ _ _ _ _ _ (hamiltonian_preparation_weyl h hh) hC
  simpa only [Matrix.mul_zero,Matrix.zero_mul,add_zero,hamiltonianInputChannel,
    hamiltonianInputGaussianData] using hw

lemma hamiltonian_input_response_det (Phi : GaussianChannel1) (h : Mat2) (hh : h.PosDef) :
    Matrix.det (hamiltonianInputGaussianData Phi h).X = Matrix.det Phi.X := by
  simp only [hamiltonianInputGaussianData,Matrix.det_mul,input_hamiltonian_preparation_det h hh,mul_one]

/-- Physicality remains the genuine complex matrix CP condition. -/
theorem hamiltonian_input_gaussian_physical (Phi : GaussianChannel1) (hCP : Phi.Physical)
    (h : Mat2) (hh : h.PosDef) : (hamiltonianInputGaussianData Phi h).Physical := by
  apply GaussianChannel1.noisePSD_CPScalar_implies_physical (hamiltonianInputGaussianData Phi h)
    (GaussianChannel1.physical_implies_noisePSD Phi hCP)
  have hs := GaussianChannel1.physical_implies_CPScalar Phi hCP
  change |1-Matrix.det (hamiltonianInputGaussianData Phi h).X|/2 ≤
    Real.sqrt (Matrix.det Phi.Y)
  rw [hamiltonian_input_response_det Phi h hh]
  exact hs

/-- Full-reference EB equivalence uses the actual reversible input preparation. -/
theorem hamiltonian_input_eb_iff (C : FockChannel ℕ ℕ) (h : Mat2) (hh : h.PosDef) :
    (hamiltonianInputChannel C h hh).IsEntanglementBreaking ↔ C.IsEntanglementBreaking :=
  eb_iff_unitary_preparation C (symplecticOneUnitary _ (input_hamiltonian_preparation_det h hh))

/-- Every strictly positive finite Hamiltonian-normalized source has the same
actual operator zero test as the original channel, including singular ranks. -/
theorem hamiltonian_source_log_zero_iff_eb (C : FockChannel ℕ ℕ) (Phi : GaussianChannel1)
    (hC : ActualGaussianWeylLaw C Phi.X Phi.Y) (hCP : Phi.Physical)
    (h : Mat2) (hh : h.PosDef) (n : ℝ) (hn : 0 < n) :
    Real.log ‖(hamiltonianInputChannel C h hh).sourceTMSVOutputPT n hn‖ = 0 ↔
      C.IsEntanglementBreaking :=
  (actual_gaussian_source_log_zero_iff_eb _ _ (hamiltonian_input_gaussian_weyl C Phi hC h hh)
    (hamiltonian_input_gaussian_physical Phi hCP h hh) n hn).trans (hamiltonian_input_eb_iff C h hh)

theorem hamiltonian_source_pt_positive_iff_eb (C : FockChannel ℕ ℕ) (Phi : GaussianChannel1)
    (hC : ActualGaussianWeylLaw C Phi.X Phi.Y) (hCP : Phi.Physical)
    (h : Mat2) (hh : h.PosDef) (n : ℝ) (hn : 0 < n) :
    0 ≤ ((hamiltonianInputChannel C h hh).sourceTMSVOutputPT n hn).val ↔
      C.IsEntanglementBreaking :=
  (actual_gaussian_source_pt_positive_iff_eb _ _ (hamiltonian_input_gaussian_weyl C Phi hC h hh)
    (hamiltonian_input_gaussian_physical Phi hCP h hh) n hn).trans (hamiltonian_input_eb_iff C h hh)

theorem hamiltonian_source_log_positive_iff_not_eb (C : FockChannel ℕ ℕ) (Phi : GaussianChannel1)
    (hC : ActualGaussianWeylLaw C Phi.X Phi.Y) (hCP : Phi.Physical)
    (h : Mat2) (hh : h.PosDef) (n : ℝ) (hn : 0 < n) :
    0 < Real.log ‖(hamiltonianInputChannel C h hh).sourceTMSVOutputPT n hn‖ ↔
      ¬ C.IsEntanglementBreaking := by
  rw [actual_gaussian_source_log_positive_iff_not_eb _ _
    (hamiltonian_input_gaussian_weyl C Phi hC h hh) (hamiltonian_input_gaussian_physical Phi hCP h hh) n hn,
    hamiltonian_input_eb_iff]

/-- For any positive finite budget the same actual input attains that energy,
and its actual output tests the original channel's entanglement breaking. -/
theorem original_positive_hamiltonian_budget_zero_test (C : FockChannel ℕ ℕ) (Phi : GaussianChannel1)
    (hC : ActualGaussianWeylLaw C Phi.X Phi.Y) (hCP : Phi.Physical)
    (h : Mat2) (hh : h.PosDef) (E : ℝ) (hE : 0 < E) :
    ∃ (n : ℝ) (hn : 0 < n)
      (he : HasFiniteFockEnergy (hamiltonianPreparedSource h hh n hn).operator),
      n = E/inputHamiltonianFrequency h ∧
      quadraticInputEnergy h (hamiltonianPreparedSource h hh n hn) he - inputHamiltonianFrequency h/2 = E ∧
      (hamiltonianInputChannel C h hh).sourceTMSVOutput n hn =
        C.tensor ℕ (ofDensity (hamiltonianPreparedSource h hh n hn)) ∧
      (Real.log ‖(hamiltonianInputChannel C h hh).sourceTMSVOutputPT n hn‖ = 0 ↔
        C.IsEntanglementBreaking) := by
  obtain ⟨n,hn,he,hparam,henergy⟩ := hamiltonian_source_budget h hh E hE
  exact ⟨n,hn,he,hparam,henergy,hamiltonian_input_same_output C h hh n hn,
    hamiltonian_source_log_zero_iff_eb C Phi hC hCP h hh n hn⟩

/-- Actual non-EB outputs survive inside every positive finite energy budget. -/
theorem original_positive_hamiltonian_budget_npt (C : FockChannel ℕ ℕ) (Phi : GaussianChannel1)
    (hC : ActualGaussianWeylLaw C Phi.X Phi.Y) (hCP : Phi.Physical)
    (h : Mat2) (hh : h.PosDef) (E : ℝ) (hE : 0 < E) (hne : ¬ C.IsEntanglementBreaking) :
    ∃ (n : ℝ) (hn : 0 < n)
      (he : HasFiniteFockEnergy (hamiltonianPreparedSource h hh n hn).operator),
      quadraticInputEnergy h (hamiltonianPreparedSource h hh n hn) he - inputHamiltonianFrequency h/2 ≤ E ∧
      ¬ 0 ≤ ((hamiltonianInputChannel C h hh).sourceTMSVOutputPT n hn).val ∧
      0 < Real.log ‖(hamiltonianInputChannel C h hh).sourceTMSVOutputPT n hn‖ := by
  obtain ⟨n,hn,he,_,henergy⟩ := hamiltonian_source_budget h hh E hE
  refine ⟨n,hn,he,henergy.le,?_,?_⟩
  · exact fun hp => hne ((hamiltonian_source_pt_positive_iff_eb C Phi hC hCP h hh n hn).mp hp)
  · exact (hamiltonian_source_log_positive_iff_not_eb C Phi hC hCP h hh n hn).mpr hne

end Inflation.Bosonic

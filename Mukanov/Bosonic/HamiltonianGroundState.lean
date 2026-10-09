import Mukanov.Bosonic.HamiltonianPreparation

/-! Attainment of the original positive Hamiltonian's ground offset by an
actual normalized prepared vacuum. This is distinct from the n>0 probe test. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mukanov.Bosonic
open InnerProductSpace FockTraceClass

lemma joint_number_vacuum_diagonal (p : ℕ × ℕ) :
    fockDiagonal jointNumberVacuum.operator p = if p=(0,0) then 1 else 0 := by
  by_cases hp : p=(0,0)
  · subst p
    simp [fockDiagonal,jointNumberVacuum]
  · simp [fockDiagonal,jointNumberVacuum,rankOne_apply,ket_inner,ket_apply,hp,Ne.symm hp]

lemma joint_number_vacuum_system_number :
    (normalMoment jointNumberVacuum joint_number_vacuum_energy 0 0).re = 0 := by
  have h := normal_moment_number_sum jointNumberVacuum joint_number_vacuum_energy 0
  have hz : (fun p : ℕ × ℕ => (fockOccupation 0 p : ℝ)*fockDiagonal jointNumberVacuum.operator p) =
      fun _ => 0 := by
    funext p
    rw [joint_number_vacuum_diagonal]
    split_ifs with hp <;> simp [hp,fockOccupation]
  rw [hz] at h
  simpa using h.tsum_eq.symm

lemma joint_number_vacuum_system_energy :
    quadraticInputEnergy (1 : Mat2) jointNumberVacuum joint_number_vacuum_energy = 1/2 := by
  rw [quadratic_input_energy_identity_number,joint_number_vacuum_system_number,zero_add]

def hamiltonianGroundSource (h : Mat2) (hh : h.PosDef) : FockDensity (ℕ × ℕ) :=
  channelOutputDensity (hamiltonianPreparation h hh) jointNumberVacuum

lemma hamiltonian_ground_source_finite_energy (h : Mat2) (hh : h.PosDef) :
    HasFiniteFockEnergy (hamiltonianGroundSource h hh).operator :=
  (hamiltonian_preparation_moment_law h hh jointNumberVacuum joint_number_vacuum_energy).1

/-- The previously derived lower bound is attained by the same physical preparation. -/
theorem hamiltonian_ground_source_energy (h : Mat2) (hh : h.PosDef)
    (he : HasFiniteFockEnergy (hamiltonianGroundSource h hh).operator) :
    quadraticInputEnergy h (hamiltonianGroundSource h hh) he = inputHamiltonianFrequency h/2 := by
  change quadraticInputEnergy h (channelOutputDensity (hamiltonianPreparation h hh) jointNumberVacuum) he = _
  rw [hamiltonian_preparation_energy h hh jointNumberVacuum joint_number_vacuum_energy he,
    joint_number_vacuum_system_energy]
  ring

/-- Ground offset characterized by actual attainment and a universal form-domain bound. -/
theorem original_positive_hamiltonian_ground (h : Mat2) (hh : h.PosDef) :
    (∀ (rho : FockDensity (ℕ × ℕ)) (he : HasFiniteFockEnergy rho.operator),
      inputHamiltonianFrequency h/2 ≤ quadraticInputEnergy h rho he) ∧
    ∃ (rho : FockDensity (ℕ × ℕ)) (he : HasFiniteFockEnergy rho.operator),
      quadraticInputEnergy h rho he = inputHamiltonianFrequency h/2 := by
  exact ⟨positive_hamiltonian_ground_bound h hh,
    hamiltonianGroundSource h hh,hamiltonian_ground_source_finite_energy h hh,
    hamiltonian_ground_source_energy h hh _⟩

end Mukanov.Bosonic

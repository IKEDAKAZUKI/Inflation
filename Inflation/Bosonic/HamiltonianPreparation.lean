import Inflation.Gaussian.PositiveHamiltonian
import Inflation.Bosonic.QuadraticInputEnergy
import Inflation.Bosonic.UnitaryChannelMoments
import Inflation.Bosonic.UnitaryChannelInverse
import Inflation.Bosonic.GaussianWeylAction
import Inflation.Bosonic.VacuumOutputEnergy

/-! Constructive arbitrary-positive-h_S preparation on the original Fock space.
The finite-energy domain, original form energy, and ground offset are derived
from the actual unitary channel and actual spectral number expectation. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open FockTraceClass

def hamiltonianPreparation (h : Mat2) (hh : h.PosDef) : FockChannel ℕ ℕ :=
  symplecticOneChannel (inputHamiltonianPreparationMatrix h) (input_hamiltonian_preparation_det h hh)

def hamiltonianNormalization (h : Mat2) (hh : h.PosDef) : FockChannel ℕ ℕ :=
  symplecticOneChannel (positiveNoiseLeft h) (positive_noise_left_det h hh.posSemidef hh.det_pos)

lemma hamiltonian_preparation_weyl (h : Mat2) (hh : h.PosDef) :
    ActualGaussianWeylLaw (hamiltonianPreparation h hh) (inputHamiltonianPreparationMatrix h) 0 :=
  implemented_unitary_gaussian_law _ _
    (symplectic_one_implements _ (input_hamiltonian_preparation_det h hh))

lemma hamiltonian_normalization_weyl (h : Mat2) (hh : h.PosDef) :
    ActualGaussianWeylLaw (hamiltonianNormalization h hh) (positiveNoiseLeft h) 0 :=
  implemented_unitary_gaussian_law _ _
    (symplectic_one_implements _ (positive_noise_left_det h hh.posSemidef hh.det_pos))

lemma hamiltonian_preparation_moment_law (h : Mat2) (hh : h.PosDef) :
    HasJointMomentLaw (hamiltonianPreparation h hh) (inputHamiltonianPreparationMatrix h) 0 :=
  symplectic_one_moment_law _ (input_hamiltonian_preparation_det h hh)

lemma hamiltonian_normalization_moment_law (h : Mat2) (hh : h.PosDef) :
    HasJointMomentLaw (hamiltonianNormalization h hh) (positiveNoiseLeft h) 0 :=
  symplectic_one_moment_law _ (positive_noise_left_det h hh.posSemidef hh.det_pos)

/-- Inverse at the full trace-class/reference channel level; arbitrary phases cancel. -/
theorem hamiltonian_preparation_normalization_inverse (h : Mat2) (hh : h.PosDef) :
    (hamiltonianPreparation h hh).comp (hamiltonianNormalization h hh) = FockChannel.identity ℕ := by
  have hw := actual_gaussian_weyl_comp _ _ _ _ _ _
    (hamiltonian_normalization_weyl h hh) (hamiltonian_preparation_weyl h hh)
  simp only [Matrix.mul_zero,Matrix.zero_mul,add_zero,input_hamiltonian_preparation_left h hh] at hw
  exact actual_gaussian_weyl_unique _ _ 1 0 hw actual_gaussian_identity

theorem hamiltonian_normalization_preparation_inverse (h : Mat2) (hh : h.PosDef) :
    (hamiltonianNormalization h hh).comp (hamiltonianPreparation h hh) = FockChannel.identity ℕ := by
  have hw := actual_gaussian_weyl_comp _ _ _ _ _ _
    (hamiltonian_preparation_weyl h hh) (hamiltonian_normalization_weyl h hh)
  simp only [Matrix.mul_zero,Matrix.zero_mul,add_zero,input_hamiltonian_left_preparation h hh] at hw
  exact actual_gaussian_weyl_unique _ _ 1 0 hw actual_gaussian_identity

/-- The preparation energy law holds for arbitrary mixed inputs, not just the probe. -/
theorem hamiltonian_preparation_energy (h : Mat2) (hh : h.PosDef)
    (rho : FockDensity (ℕ × ℕ)) (he : HasFiniteFockEnergy rho.operator)
    (hout : HasFiniteFockEnergy (channelOutputDensity (hamiltonianPreparation h hh) rho).operator) :
    quadraticInputEnergy h (channelOutputDensity (hamiltonianPreparation h hh) rho) hout =
      inputHamiltonianFrequency h * quadraticInputEnergy (1 : Mat2) rho he := by
  rw [quadratic_input_energy_channel_transport _ _ _ (hamiltonian_preparation_moment_law h hh)
    rho he hout,input_hamiltonian_canonical_congruence h hh]
  exact quadratic_input_energy_value_smul _ _ _ _

/-- The original omega/2 is a lower bound on every density in the original finite form domain. -/
theorem positive_hamiltonian_ground_bound (h : Mat2) (hh : h.PosDef)
    (rho : FockDensity (ℕ × ℕ)) (he : HasFiniteFockEnergy rho.operator) :
    inputHamiltonianFrequency h/2 ≤ quadraticInputEnergy h rho he := by
  let rho0 := channelOutputDensity (hamiltonianNormalization h hh) rho
  have he0 : HasFiniteFockEnergy rho0.operator := (hamiltonian_normalization_moment_law h hh rho he).1
  have hout := (hamiltonian_preparation_moment_law h hh rho0 he0).1
  have hi : channelOutputDensity (hamiltonianPreparation h hh) rho0 = rho := by
    change channelOutputDensity (hamiltonianPreparation h hh)
      (channelOutputDensity (hamiltonianNormalization h hh) rho) = rho
    rw [← channel_output_density_comp,hamiltonian_preparation_normalization_inverse]
    rfl
  have heq : quadraticInputEnergy h rho he =
      inputHamiltonianFrequency h * quadraticInputEnergy (1 : Mat2) rho0 he0 := by
    simpa only [hi] using hamiltonian_preparation_energy h hh rho0 he0 hout
  rw [heq]
  have hb := quadratic_input_energy_identity_ground rho0 he0
  nlinarith [input_hamiltonian_frequency_pos h hh]

/-- Same source density, prepared with the actually constructed Hamiltonian unitary. -/
def hamiltonianPreparedSource (h : Mat2) (hh : h.PosDef) (n : ℝ) (hn : 0 < n) :
    FockDensity (ℕ × ℕ) := channelOutputDensity (hamiltonianPreparation h hh) (sourceTMSV n hn)

theorem hamiltonian_prepared_source_moments (h : Mat2) (hh : h.PosDef) (n : ℝ) (hn : 0 < n) :
    HasFiniteFockEnergy (hamiltonianPreparedSource h hh n hn).operator ∧
      HasFockCovariance (hamiltonianPreparedSource h hh n hn).operator 0
        (channelMomentCovariance (inputHamiltonianPreparationMatrix h) 0 (tmsvCovariance n)) := by
  let Phi : OneModeGaussianData := ⟨inputHamiltonianPreparationMatrix h,0,by simp⟩
  have hm := channel_moment_law_source (hamiltonianPreparation h hh) Phi
    (hamiltonian_preparation_moment_law h hh) n hn
  rw [← channel_moment_covariance_original_source] at hm
  exact hm

/-- Exact physical energy, with the original Hamiltonian ground offset. -/
theorem hamiltonian_prepared_source_energy (h : Mat2) (hh : h.PosDef) (n : ℝ) (hn : 0 < n)
    (he : HasFiniteFockEnergy (hamiltonianPreparedSource h hh n hn).operator) :
    quadraticInputEnergy h (hamiltonianPreparedSource h hh n hn) he =
      inputHamiltonianFrequency h * (n+1/2) := by
  rw [quadratic_input_energy_of_moments _ _ he _ _ (hamiltonian_prepared_source_moments h hh n hn).2]
  have hm : channelMomentMean (inputHamiltonianPreparationMatrix h) 0 = 0 := by
    simp [channelMomentMean]
  rw [← hm,quadratic_input_energy_value_transport,input_hamiltonian_canonical_congruence h hh,
    quadratic_input_energy_value_smul,quadratic_input_energy_value_tmsv]

theorem hamiltonian_prepared_source_excitation (h : Mat2) (hh : h.PosDef) (n : ℝ) (hn : 0 < n)
    (he : HasFiniteFockEnergy (hamiltonianPreparedSource h hh n hn).operator) :
    quadraticInputEnergy h (hamiltonianPreparedSource h hh n hn) he - inputHamiltonianFrequency h/2 =
      n * inputHamiltonianFrequency h := by
  rw [hamiltonian_prepared_source_energy]
  ring

/-- Every strictly positive finite excitation budget is attained, not merely bounded. -/
theorem hamiltonian_source_budget (h : Mat2) (hh : h.PosDef) (E : ℝ) (hE : 0 < E) :
    ∃ (n : ℝ) (hn : 0 < n)
      (he : HasFiniteFockEnergy (hamiltonianPreparedSource h hh n hn).operator),
      n = E/inputHamiltonianFrequency h ∧
      quadraticInputEnergy h (hamiltonianPreparedSource h hh n hn) he - inputHamiltonianFrequency h/2 = E := by
  have hn : 0 < E/inputHamiltonianFrequency h := div_pos hE (input_hamiltonian_frequency_pos h hh)
  refine ⟨E/inputHamiltonianFrequency h,hn,(hamiltonian_prepared_source_moments h hh _ hn).1,rfl,?_⟩
  rw [hamiltonian_prepared_source_excitation,div_mul_cancel₀ _ (input_hamiltonian_frequency_pos h hh).ne']

end Inflation.Bosonic

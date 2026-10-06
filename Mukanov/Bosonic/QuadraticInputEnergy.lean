import Mukanov.Bosonic.SpectralMomentEnergy
import Mukanov.Bosonic.ChannelSourceMoments

/-! The original first-mode quadratic Hamiltonian evaluated on the actual
CFC-square-root quadrature forms. All states retain their finite-energy domains. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mukanov.Bosonic

/-- A finite algebraic contraction, later identified with the actual form. -/
def quadraticInputEnergyValue (h : Mat2) (d : TwoModeQuadratureIndex → ℝ)
    (V : JointPhaseMatrix) : ℝ :=
  (∑ i : Fin 2, ∑ j : Fin 2, h i j * (V (0,i) (0,j) + d (0,i)*d (0,j)))/2

/-- Expectation of R_S^T h R_S / 2 on the given actual density. -/
def quadraticInputEnergy (h : Mat2) (rho : FockDensity (ℕ × ℕ))
    (he : HasFiniteFockEnergy rho.operator) : ℝ :=
  quadraticInputEnergyValue h (densityQuadratureMean rho he) (finiteEnergyCovariance rho he)

/-- This value is the original symmetric quadratic form, including cross terms. -/
theorem quadratic_input_energy_as_form (h : Mat2) (rho : FockDensity (ℕ × ℕ))
    (he : HasFiniteFockEnergy rho.operator) :
    quadraticInputEnergy h rho he =
      (∑ i : Fin 2, ∑ j : Fin 2, h i j *
        (fockHSInner (quadratureOnSqrt rho.operator rho.positive he (0,i))
          (quadratureOnSqrt rho.operator rho.positive he (0,j))).re)/2 := by
  simp only [quadraticInputEnergy,quadraticInputEnergyValue,purification_intrinsic_covariance_raw,
    sub_add_cancel]

lemma quadratic_input_energy_value_smul (a : ℝ) (h : Mat2)
    (d : TwoModeQuadratureIndex → ℝ) (V : JointPhaseMatrix) :
    quadraticInputEnergyValue (a • h) d V = a*quadraticInputEnergyValue h d V := by
  simp [quadraticInputEnergyValue,Fin.sum_univ_two]
  ring

/-- Exact noncommutative congruence on arbitrary input moments. -/
theorem quadratic_input_energy_value_transport (h S : Mat2)
    (d : TwoModeQuadratureIndex → ℝ) (V : JointPhaseMatrix) :
    quadraticInputEnergyValue h (channelMomentMean S d) (channelMomentCovariance S 0 V) =
      quadraticInputEnergyValue (S.transpose*h*S) d V := by
  simp [quadraticInputEnergyValue,channelMomentMean,channelMomentCovariance,
    firstModeMatrix,firstModeNoise,Mat2.transpose,Matrix.mul_apply,Matrix.transpose_apply,
    Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Fin.sum_univ_two]
  ring

/-- Actual moment identification fixes the energy of the same density. -/
theorem quadratic_input_energy_of_moments (h : Mat2) (rho : FockDensity (ℕ × ℕ))
    (he : HasFiniteFockEnergy rho.operator) (d : TwoModeQuadratureIndex → ℝ)
    (V : JointPhaseMatrix) (hm : HasFockCovariance rho.operator d V) :
    quadraticInputEnergy h rho he = quadraticInputEnergyValue h d V := by
  obtain ⟨hd,hV⟩ := mixed_fock_moments_unique (finite_energy_density_covariance rho he) hm
  simp only [quadraticInputEnergy,hd,hV]

/-- An actual zero-noise moment law gives the Hamiltonian congruence for every
mixed system-reference input. Output energy is supplied by the proved moment law. -/
theorem quadratic_input_energy_channel_transport (C : FockChannel ℕ ℕ) (S h : Mat2)
    (hC : HasJointMomentLaw C S 0) (rho : FockDensity (ℕ × ℕ))
    (he : HasFiniteFockEnergy rho.operator)
    (hout : HasFiniteFockEnergy (channelOutputDensity C rho).operator) :
    quadraticInputEnergy h (channelOutputDensity C rho) hout =
      quadraticInputEnergy (S.transpose*h*S) rho he := by
  rw [quadratic_input_energy_of_moments h _ hout _ _ (hC rho he).2,
    quadratic_input_energy_value_transport]
  rfl

/-- The unit-frequency system Hamiltonian is the actual number expectation plus 1/2. -/
theorem quadratic_input_energy_identity_number (rho : FockDensity (ℕ × ℕ))
    (he : HasFiniteFockEnergy rho.operator) :
    quadraticInputEnergy (1 : Mat2) rho he = (normalMoment rho he 0 0).re+1/2 := by
  rw [quadratic_input_energy_as_form]
  simp only [Fin.sum_univ_two,Matrix.one_apply,ite_true,
    show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide,
    if_false,one_mul,zero_mul,zero_add,add_zero,quadrature_raw_moment_chart]
  norm_num
  ring

/-- Spectral positivity, not covariance positivity alone, supplies the ground bound. -/
theorem quadratic_input_energy_identity_ground (rho : FockDensity (ℕ × ℕ))
    (he : HasFiniteFockEnergy rho.operator) :
    1/2 ≤ quadraticInputEnergy (1 : Mat2) rho he := by
  rw [quadratic_input_energy_identity_number]
  have hn : 0 ≤ (normalMoment rho he 0 0).re := by
    rw [← (normal_moment_number_sum rho he 0).tsum_eq]
    exact tsum_nonneg (fun p => mul_nonneg (Nat.cast_nonneg _) (fock_diagonal_nonneg rho.positive p))
  linarith

lemma quadratic_input_energy_value_tmsv (n : ℝ) :
    quadraticInputEnergyValue (1 : Mat2) 0 (tmsvCovariance n) = n+1/2 := by
  simp [quadraticInputEnergyValue,tmsvCovariance,tmsvV,Fin.sum_univ_two]

end Mukanov.Bosonic

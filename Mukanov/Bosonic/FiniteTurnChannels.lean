import Mukanov.Bosonic.FiniteTurnDynamics
import Mukanov.Bosonic.GaussianRetainedDilation
import Mukanov.Bosonic.AllRankGaussianZero
import Mukanov.Bosonic.ActualLogNegativity

/-! Original finite-turn replacement channel at x_Lambda=20. The environment
is the actual marginal of the reference evolved from x_i=250. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mukanov.Bosonic
open FockTraceClass
open scoped ComplexOrder

/-- Original retained reference covariance, including prior system-environment evolution. -/
def finiteTurnEnvironmentCovariance (p : FiniteTurnParameters) : Mat2 :=
  block22 (finiteTurnReferenceCovariance p finiteTurnReplacement)

theorem finite_turn_environment_symmetric (p : FiniteTurnParameters) :
    (finiteTurnEnvironmentCovariance p).IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp
    (original_covariance_environment_block_positive _
      (finite_turn_reference_covariance_positive p finiteTurnReplacement)).isHermitian

/-- Quantum uncertainty belongs to the same actual retained covariance. -/
theorem finite_turn_environment_quantum (p : FiniteTurnParameters) :
    IsQuantumCovariance (finiteTurnEnvironmentCovariance p) := by
  have h := (symplecticVacuum_uncertainty (finite_turn_fundamental_symplectic p finiteTurnReplacement)).submatrix
    (fun i : Fin 2 => (1,i))
  change (covarianceUncertaintyMatrix (finiteTurnEnvironmentCovariance p)).PosSemidef
  convert h using 1
  ext i j
  simp [covarianceUncertaintyMatrix,covariance4Uncertainty,complexify2,complexify4,
    finiteTurnEnvironmentCovariance,finiteTurnReferenceCovariance,block22,omega4]

def finiteTurnFlow (p : FiniteTurnParameters) (x : FiniteTurnScale) : Mat4 :=
  fundamentalFlow (finiteTurnFundamental p) x.val finiteTurnReplacement.val

theorem finite_turn_flow_symplectic (p : FiniteTurnParameters) (x : FiniteTurnScale) :
    IsPaperSymplectic (finiteTurnFlow p x) := by
  have hS := finite_turn_fundamental_symplectic p finiteTurnReplacement
  have hi : IsPaperSymplectic ((finiteTurnFundamental p finiteTurnReplacement.val)⁻¹) := by
    let A := finiteTurnFundamental p finiteTurnReplacement.val
    change A⁻¹*omega4*A⁻¹.transpose=omega4
    calc
      _ = A⁻¹*(A*omega4*A.transpose)*A⁻¹.transpose := by rw [hS]
      _ = (A⁻¹*A)*omega4*(A⁻¹*A).transpose := by rw [Matrix.transpose_mul]; noncomm_ring
      _ = _ := by rw [paperSymplectic_inv_mul hS]; simp
  exact paperSymplectic_mul (finite_turn_fundamental_symplectic p x) hi

def finiteTurnGaussianData (p : FiniteTurnParameters) (x : FiniteTurnScale) : GaussianChannel1 where
  X := systemBlock (finiteTurnFlow p x)
  Y := msChannelNoise (environmentBlock (finiteTurnFlow p x)) (finiteTurnEnvironmentCovariance p)
  y_symm := msChannelNoise_isSymm _ _ (finite_turn_environment_symmetric p)

theorem finite_turn_gaussian_physical (p : FiniteTurnParameters) (x : FiniteTurnScale) :
    (finiteTurnGaussianData p x).Physical :=
  ms_gaussian_cp_of_paperSymplectic (finite_turn_flow_symplectic p x) (finite_turn_environment_quantum p)

def finiteTurnReplacementChannel (p : FiniteTurnParameters) (x : FiniteTurnScale) : FockChannel ℕ ℕ :=
  retainedDilation (finiteTurnPropagator p x finiteTurnReplacement)
    (ofDensity (finiteTurnReference p finiteTurnReplacement))
    ⟨(finiteTurnReference p finiteTurnReplacement).positive,
      (finiteTurnReference p finiteTurnReplacement).trace_one⟩

/-- Every complex trace-class system input follows the original X=A,Y=B Sigma_E B^T law. -/
theorem finite_turn_original_channel_weyl (p : FiniteTurnParameters) (x : FiniteTurnScale) :
    ActualGaussianWeylLaw (finiteTurnReplacementChannel p x)
      (finiteTurnGaussianData p x).X (finiteTurnGaussianData p x).Y :=
  actual_gaussian_retained_dilation _ _ (finite_turn_propagator_implements p x finiteTurnReplacement)
    (finiteTurnReference p finiteTurnReplacement) _
    (finite_turn_reference_characteristic p finiteTurnReplacement)

/-- Output finite energy and all covariance entries are derived for the same original channel. -/
theorem finite_turn_original_mixed_moments (p : FiniteTurnParameters) (x : FiniteTurnScale)
    (rho : FockDensity (ℕ × ℕ)) (he : HasFiniteFockEnergy rho.operator) :
    HasFiniteFockEnergy (channelOutputDensity (finiteTurnReplacementChannel p x) rho).operator ∧
      HasFockCovariance (channelOutputDensity (finiteTurnReplacementChannel p x) rho).operator
        (channelMomentMean (finiteTurnGaussianData p x).X (densityQuadratureMean rho he))
        (channelMomentCovariance (finiteTurnGaussianData p x).X (finiteTurnGaussianData p x).Y
          (finiteEnergyCovariance rho he)) :=
  actual_gaussian_all_rank_moment_law _ _ (finite_turn_original_channel_weyl p x)
    (finite_turn_gaussian_physical p x) rho he

theorem finite_turn_original_source_moments (p : FiniteTurnParameters) (x : FiniteTurnScale)
    (n : ℝ) (hn : 0<n) :
    HasFiniteFockEnergy ((finiteTurnReplacementChannel p x).sourceTMSVOutput n hn).val ∧
      HasFockCovariance ((finiteTurnReplacementChannel p x).sourceTMSVOutput n hn).val 0
        (tmsvOutputCovariance (finiteTurnGaussianData p x).toOneModeGaussianData n) :=
  actual_gaussian_all_rank_source_moments _ _ (finite_turn_original_channel_weyl p x)
    (finite_turn_gaussian_physical p x) n hn

/-- Quantitative logarithmic negativity of the same actual original finite-turn output PT. -/
theorem finite_turn_original_log_negativity (p : FiniteTurnParameters) (x : FiniteTurnScale)
    (n : ℝ) (hn : 0<n) :
    Real.log ‖(finiteTurnReplacementChannel p x).sourceTMSVOutputPT n hn‖=
      max 0 (-Real.log (2*Mukanov.Sp4.smallestSymplecticFrequency
        (referencePTCovariance (tmsvOutputCovariance (finiteTurnGaussianData p x).toOneModeGaussianData n)))) :=
  actual_gaussian_source_log_negativity _ _ (finite_turn_original_channel_weyl p x)
    (finite_turn_gaussian_physical p x) n hn

theorem finite_turn_original_finite_energy_eb (p : FiniteTurnParameters) (x : FiniteTurnScale)
    (n : ℝ) (hn : 0<n) :
    Real.log ‖(finiteTurnReplacementChannel p x).sourceTMSVOutputPT n hn‖=0 ↔
      (finiteTurnReplacementChannel p x).IsEntanglementBreaking :=
  actual_gaussian_source_log_zero_iff_eb _ _ (finite_turn_original_channel_weyl p x)
    (finite_turn_gaussian_physical p x) n hn

theorem finite_turn_original_nonpositive_response_eb (p : FiniteTurnParameters) (x : FiniteTurnScale)
    (hresponse : Matrix.det (systemBlock (finiteTurnFlow p x)) ≤ 0) :
    (finiteTurnReplacementChannel p x).IsEntanglementBreaking :=
  actual_phase_conjugating_eb _ _ (finite_turn_original_channel_weyl p x)
    (finite_turn_gaussian_physical p x) hresponse

/-- Original benchmark late-time quantity, at the exact original n=1/5 and N_f=6.
This identity does not assert a numerical enclosure or a nonzero lower bound. -/
theorem original_benchmark_late_negativity :
    let p := originalFiniteTurn
    let x := finiteTurnAtEfold p 6
    Real.log ‖(finiteTurnReplacementChannel p x).sourceTMSVOutputPT (1/5) (by norm_num)‖=
      max 0 (-Real.log (2*Mukanov.Sp4.smallestSymplecticFrequency
        (referencePTCovariance (tmsvOutputCovariance (finiteTurnGaussianData p x).toOneModeGaussianData (1/5))))) :=
  finite_turn_original_log_negativity originalFiniteTurn (finiteTurnAtEfold originalFiniteTurn 6)
    (1/5) (by norm_num)

/-- Zero elapsed propagation leaves the original arbitrary input channel unchanged. -/
theorem finite_turn_flow_at_preparation (p : FiniteTurnParameters) :
    finiteTurnFlow p finiteTurnReplacement=1 :=
  paperSymplectic_mul_inv (finite_turn_fundamental_symplectic p finiteTurnReplacement)

theorem finite_turn_data_at_preparation (p : FiniteTurnParameters) :
    (finiteTurnGaussianData p finiteTurnReplacement).X=1 ∧
      (finiteTurnGaussianData p finiteTurnReplacement).Y=0 := by
  constructor
  · change systemBlock (finiteTurnFlow p finiteTurnReplacement)=1
    rw [finite_turn_flow_at_preparation]
    ext i j
    simp [systemBlock,Matrix.one_apply]
  · change msChannelNoise (environmentBlock (finiteTurnFlow p finiteTurnReplacement))
      (finiteTurnEnvironmentCovariance p)=0
    rw [finite_turn_flow_at_preparation]
    have hz : environmentBlock (1 : Mat4)=0 := by
      ext i j
      simp [environmentBlock,Matrix.one_apply]
    rw [hz]
    simp [msChannelNoise]

theorem finite_turn_replacement_is_identity (p : FiniteTurnParameters) :
    finiteTurnReplacementChannel p finiteTurnReplacement=FockChannel.identity ℕ := by
  have hw := finite_turn_original_channel_weyl p finiteTurnReplacement
  rw [(finite_turn_data_at_preparation p).1,(finite_turn_data_at_preparation p).2] at hw
  exact actual_gaussian_weyl_unique _ _ 1 0 hw actual_gaussian_identity

/-- The original positive input-Hamiltonian preparation remains available. -/
theorem finite_turn_general_hamiltonian_negativity (p : FiniteTurnParameters) (x : FiniteTurnScale)
    (h : Mat2) (hh : h.PosDef) (n : ℝ) (hn : 0<n) :
    Real.log ‖(hamiltonianInputChannel (finiteTurnReplacementChannel p x) h hh).sourceTMSVOutputPT n hn‖=
      max 0 (-Real.log (2*Mukanov.Sp4.smallestSymplecticFrequency
        (referencePTCovariance (tmsvOutputCovariance
          (hamiltonianInputGaussianData (finiteTurnGaussianData p x) h).toOneModeGaussianData n)))) :=
  actual_hamiltonian_source_log_negativity _ _ (finite_turn_original_channel_weyl p x)
    (finite_turn_gaussian_physical p x) h hh n hn

end Mukanov.Bosonic

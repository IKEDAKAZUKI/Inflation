import Mukanov.Bosonic.ChannelSourceMoments
import Mukanov.Bosonic.UnitaryChannelMoments
import Mukanov.QSI.SlowResponse

/-! Original Hamiltonian input coordinates z=(sqrt(mu) Q,P/sqrt(mu)).
The source preparation uses the actual unitary implementing the SAME source
qsiHamiltonianScale, and its excitation energy is evaluated on its intrinsic
quadrature forms. This is the free positive patch Hamiltonian, not a coupled
instantaneous Hamiltonian. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mukanov.Bosonic
open FockTraceClass

lemma qsi_hamiltonian_scale_det (mu : ℝ) (hm : 0 < mu) :
    Matrix.det (qsiHamiltonianScale mu) = 1 := by
  have hs : Real.sqrt mu ≠ 0 := (Real.sqrt_pos.mpr hm).ne'
  simp [qsiHamiltonianScale,Mat2.ofEntries,Matrix.det_fin_two,hs]

/-- Actual preparation map from normalized input to the original Q,P variables. -/
def qsiEnergyPreparation (mu : ℝ) (hm : 0 < mu) : FockChannel ℕ ℕ :=
  symplecticOneChannel (qsiHamiltonianScale mu) (qsi_hamiltonian_scale_det mu hm)

def qsiEnergyPreparedInput (mu : ℝ) (hm : 0 < mu) (n : ℝ) (hn : 0 < n) :
    FockDensity (ℕ × ℕ) := channelOutputDensity (qsiEnergyPreparation mu hm) (sourceTMSV n hn)

/-- Original preparation covariance is transported through its actual Fock unitary. -/
theorem qsi_energy_prepared_input_moments (mu : ℝ) (hm : 0 < mu) (n : ℝ) (hn : 0 < n) :
    HasFiniteFockEnergy (qsiEnergyPreparedInput mu hm n hn).operator ∧
      HasFockCovariance (qsiEnergyPreparedInput mu hm n hn).operator 0
        (channelMomentCovariance (qsiHamiltonianScale mu) 0 (tmsvCovariance n)) := by
  let Phi : OneModeGaussianData := ⟨qsiHamiltonianScale mu,0,by simp⟩
  have h := channel_moment_law_source (qsiEnergyPreparation mu hm) Phi
    (symplectic_one_moment_law _ (qsi_hamiltonian_scale_det mu hm)) n hn
  rw [← channel_moment_covariance_original_source] at h
  exact h

/-- Positive free-patch Hamiltonian expectation as original quadratic-form moments. -/
def qsiPatchInputEnergy (mu : ℝ) (rho : FockDensity (ℕ × ℕ))
    (he : HasFiniteFockEnergy rho.operator) : ℝ :=
  (mu^2*(finiteEnergyCovariance rho he (0,0) (0,0) + (densityQuadratureMean rho he (0,0))^2) +
    finiteEnergyCovariance rho he (0,1) (0,1) + (densityQuadratureMean rho he (0,1))^2)/2

/-- This same energy is the HS quadratic form of Q and P on the actual square root. -/
theorem qsi_patch_energy_quadrature_form (mu : ℝ) (rho : FockDensity (ℕ × ℕ))
    (he : HasFiniteFockEnergy rho.operator) :
    qsiPatchInputEnergy mu rho he =
      (mu^2*(fockHSInner (quadratureOnSqrt rho.operator rho.positive he (0,0))
        (quadratureOnSqrt rho.operator rho.positive he (0,0))).re +
      (fockHSInner (quadratureOnSqrt rho.operator rho.positive he (0,1))
        (quadratureOnSqrt rho.operator rho.positive he (0,1))).re)/2 := by
  simp only [qsiPatchInputEnergy,purification_intrinsic_covariance_raw,pow_two]
  ring

/-- The actual Hamiltonian-normalized source has excitation n*mu and the original mu/2 offset. -/
theorem qsi_energy_prepared_input_excitation (mu : ℝ) (hm : 0 < mu) (n : ℝ) (hn : 0 < n)
    (he : HasFiniteFockEnergy (qsiEnergyPreparedInput mu hm n hn).operator) :
    qsiPatchInputEnergy mu (qsiEnergyPreparedInput mu hm n hn) he - mu/2 = n*mu := by
  have hu := mixed_fock_moments_unique
    (finite_energy_density_covariance (qsiEnergyPreparedInput mu hm n hn) he)
    (qsi_energy_prepared_input_moments mu hm n hn).2
  have hs : (Real.sqrt mu)^2 = mu := Real.sq_sqrt hm.le
  have hne : Real.sqrt mu ≠ 0 := (Real.sqrt_pos.mpr hm).ne'
  simp only [qsiPatchInputEnergy,hu.1,hu.2,Pi.zero_apply,zero_pow (by norm_num : (2:ℕ) ≠ 0),add_zero]
  simp [channelMomentCovariance,firstModeMatrix,firstModeNoise,qsiHamiltonianScale,
    tmsvCovariance,tmsvV,tmsvC,tmsvZ,Mat2.ofEntries,Matrix.mul_apply,
    Fintype.sum_prod_type,Fin.sum_univ_two]
  field_simp
  have hs4 : (Real.sqrt mu)^4 = mu^2 := by
    calc
      _ = ((Real.sqrt mu)^2)^2 := by ring
      _ = mu^2 := by rw [hs]
  simp only [hs4,hs]
  ring

end Mukanov.Bosonic

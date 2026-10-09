import Inflation.Bosonic.ChannelMomentLaw
import Inflation.Gaussian.FockCovariance
import Inflation.Gaussian.TMSVOutput
import Inflation.Bosonic.SpectralMomentEnergy

/-! Generic source-facing consequences of a proved mixed-input moment law.
The source is the original finite-energy TMSV, with unchanged spectral weight. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open FockTraceClass

lemma first_mode_matrix_original_blocks (X : OnePhaseMatrix) :
    firstModeMatrix X = fromBlocks X 0 0 1 := by
  ext ⟨i,a⟩ ⟨j,b⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
    simp [firstModeMatrix,fromBlocks]

lemma first_mode_noise_original_blocks (Y : OnePhaseMatrix) :
    firstModeNoise Y = fromBlocks Y 0 0 0 := by
  ext ⟨i,a⟩ ⟨j,b⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
    simp [firstModeNoise,fromBlocks]

lemma channel_moment_covariance_original_source (Phi : OneModeGaussianData) (n : ℝ) :
    channelMomentCovariance Phi.X Phi.Y (tmsvCovariance n) = tmsvOutputCovariance Phi n := by
  rw [channelMomentCovariance,first_mode_matrix_original_blocks,first_mode_noise_original_blocks]
  rfl

/-- Source energy and covariance follow from the general mixed-input law. -/
theorem channel_moment_law_source (C : FockChannel ℕ ℕ) (Phi : OneModeGaussianData)
    (hC : HasJointMomentLaw C Phi.X Phi.Y) (n : ℝ) (hn : 0 < n) :
    HasFiniteFockEnergy (C.sourceTMSVOutput n hn).val ∧
      HasFockCovariance (C.sourceTMSVOutput n hn).val 0 (tmsvOutputCovariance Phi n) := by
  let rho := sourceTMSV n hn
  have he : HasFiniteFockEnergy rho.operator := (source_tmsv_energy_sum n hn).summable
  have hin := pure_fock_covariance_is_mixed (source_tmsv_operator_covariance hn)
  have hu := mixed_fock_moments_unique (finite_energy_density_covariance rho he) hin
  obtain ⟨heout,hV⟩ := hC rho he
  rw [hu.1,hu.2,channel_moment_covariance_original_source] at hV
  have hz : channelMomentMean Phi.X 0 = 0 := by simp [channelMomentMean]
  rw [hz] at hV
  exact ⟨heout,hV⟩

/-- The actual intrinsic entries are unique for every witness of the same domain. -/
theorem channel_source_intrinsic_moments (C : FockChannel ℕ ℕ) (Phi : OneModeGaussianData)
    (hC : HasJointMomentLaw C Phi.X Phi.Y) (n : ℝ) (hn : 0 < n)
    (he : HasFiniteFockEnergy (channelOutputDensity C (sourceTMSV n hn)).operator) :
    densityQuadratureMean (channelOutputDensity C (sourceTMSV n hn)) he = 0 ∧
      finiteEnergyCovariance (channelOutputDensity C (sourceTMSV n hn)) he = tmsvOutputCovariance Phi n :=
  mixed_fock_moments_unique (finite_energy_density_covariance _ he)
    (channel_moment_law_source C Phi hC n hn).2

/-- Summable energy of the original SR number operator, preserving its vacuum offset. -/
theorem channel_source_spectral_energy (C : FockChannel ℕ ℕ) (Phi : OneModeGaussianData)
    (hC : HasJointMomentLaw C Phi.X Phi.Y) (n : ℝ) (hn : 0 < n) :
    HasSum (fun p : ℕ × ℕ => ((p.1:ℝ)+(p.2:ℝ)+1) * fockDiagonal (C.sourceTMSVOutput n hn).val p)
      ((∑ i : Fin 2 × Fin 2, tmsvOutputCovariance Phi n i i) / 2) := by
  have h := spectral_energy_of_covariance (channelOutputDensity C (sourceTMSV n hn))
    0 (tmsvOutputCovariance Phi n) (channel_moment_law_source C Phi hC n hn).2
  simpa only [Pi.zero_apply,zero_pow (by norm_num : (2:ℕ) ≠ 0),add_zero,fockEnergyWeight,channelOutputDensity,FockChannel.sourceTMSVOutput] using h

end Inflation.Bosonic

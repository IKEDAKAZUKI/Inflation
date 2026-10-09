import Mukanov.Bosonic.PureLossComposition
import Mukanov.Bosonic.ChannelMomentLaw
import Mukanov.Bosonic.PureLossCovariance
import Mukanov.Bosonic.SqueezingGraph
import Mukanov.Bosonic.VacuumMomentDomain

/-! Original loss and amplifier moment laws on arbitrary finite-energy mixed
SR inputs. The amplifier is applied through its actual vacuum dilation, not
the special pure-TMSV source theorem. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace Mukanov.Bosonic
open FockTraceClass

lemma loss_mean_channel_formula (eta : ℝ) (d : TwoModeQuadratureIndex → ℝ) :
    lossMean eta d = channelMomentMean (Real.sqrt eta • (1 : OnePhaseMatrix)) d := by
  funext ⟨i,a⟩
  fin_cases i <;> fin_cases a <;>
    simp [lossMean,lossQuadratureScale,channelMomentMean,firstModeMatrix,Matrix.mulVec,
      dotProduct,Fintype.sum_prod_type,Fin.sum_univ_two]

lemma loss_covariance_channel_formula (eta : ℝ) (V : JointPhaseMatrix) :
    lossCovariance eta V = channelMomentCovariance
      (Real.sqrt eta • (1 : OnePhaseMatrix)) (((1-eta)/2) • (1 : OnePhaseMatrix)) V := by
  ext ⟨i,a⟩ ⟨j,b⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
    simp [lossCovariance,lossQuadratureScale,lossJointNoise,channelMomentCovariance,firstModeMatrix,
      firstModeNoise,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two] <;> ring

/-- Both loss endpoints are included and output energy is derived. -/
theorem pure_loss_joint_moment_law (eta : ℝ) (h0 : 0 ≤ eta) (h1 : eta ≤ 1) :
    HasJointMomentLaw (pureLossFockChannel eta h0 h1)
      (Real.sqrt eta • (1 : OnePhaseMatrix)) (((1-eta)/2) • (1 : OnePhaseMatrix)) := by
  intro rho he
  have hf := pure_loss_density_finite_energy rho he eta h0 h1
  have hV := pure_loss_covariance_action rho he eta h0 h1 (finite_energy_density_covariance rho he)
  rw [loss_mean_channel_formula,loss_covariance_channel_formula] at hV
  exact ⟨hf,hV⟩

lemma amplifier_mean_channel_formula (lam : ℝ) (d : TwoModeQuadratureIndex → ℝ) :
    mixedReducedMean (squeezingSymplectic lam) d
      (oneModeMean numberVacuumDensity number_vacuum_one_mode_energy) =
      channelMomentMean (squeezingScale lam • (1 : OnePhaseMatrix)) d := by
  funext ⟨i,a⟩
  fin_cases i <;> fin_cases a <;>
    simp [mixedReducedMean,reducedInputMatrix,reducedEnvironmentMatrix,preparedMomentCoefficients,
      squeezingSymplectic,number_vacuum_mean,channelMomentMean,firstModeMatrix,Matrix.mulVec,
      dotProduct,Fintype.sum_prod_type,Fin.sum_univ_two]

lemma amplifier_covariance_channel_formula (lam : ℝ) (V : JointPhaseMatrix) :
    mixedReducedCovariance (squeezingSymplectic lam) V
      (oneModeCovariance numberVacuumDensity number_vacuum_one_mode_energy) =
      channelMomentCovariance (squeezingScale lam • (1 : OnePhaseMatrix))
        (((squeezingScale lam*lam)^2/2) • (1 : OnePhaseMatrix)) V := by
  ext ⟨i,a⟩ ⟨j,b⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
    simp [mixedReducedCovariance,transportedFockCovariance,reducedInputMatrix,reducedEnvironmentMatrix,
      preparedMomentCoefficients,squeezingSymplectic,number_vacuum_covariance,channelMomentCovariance,
      firstModeMatrix,firstModeNoise,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two] <;> ring

/-- The same amplifier accepts the mixed output of a loss or arbitrary earlier channel. -/
theorem vacuum_amplifier_joint_moment_law (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam < 1) :
    HasJointMomentLaw (vacuumAmplifier lam h0 h1) (squeezingScale lam • (1 : OnePhaseMatrix))
      (((squeezingScale lam*lam)^2/2) • (1 : OnePhaseMatrix)) := by
  intro rho he
  have h := mixed_prepared_covariance_from_weyl (twoModeSqueezing lam h0 h1)
    (squeezingSymplectic lam) (squeezing_joint_weyl_law lam h0 h1)
    rho he numberVacuumDensity number_vacuum_one_mode_energy
  rw [amplifier_mean_channel_formula,amplifier_covariance_channel_formula] at h
  exact h

end Mukanov.Bosonic

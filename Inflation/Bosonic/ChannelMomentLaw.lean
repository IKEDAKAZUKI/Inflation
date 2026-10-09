import Inflation.Bosonic.CovariancePositivity
import Inflation.Bosonic.OneModeImplementation
import Inflation.Bosonic.MixedPreparedCovariance

/-! Composable original intrinsic moment laws of actual reference channels.
Finite output energy is part of the conclusion, allowing the next mixed-input
stage to be applied without assuming its output domain. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open FockTraceClass
open scoped ComplexOrder

def channelOutputDensity (C : FockChannel ℕ ℕ) (rho : FockDensity (ℕ × ℕ)) : FockDensity (ℕ × ℕ) where
  operator := (C.tensor ℕ (ofDensity rho)).val
  traceClass := (C.tensor ℕ (ofDensity rho)).property
  positive := (C.tensor_density (ofDensity rho) ⟨rho.positive,rho.trace_one⟩).1
  trace_one := (C.tensor_density (ofDensity rho) ⟨rho.positive,rho.trace_one⟩).2

lemma channel_output_density_comp (D C : FockChannel ℕ ℕ) (rho : FockDensity (ℕ × ℕ)) :
    channelOutputDensity (D.comp C) rho = channelOutputDensity D (channelOutputDensity C rho) := rfl

def firstModeNoise (Y : OnePhaseMatrix) : JointPhaseMatrix := fun i j =>
  if i.1=0 ∧ j.1=0 then Y i.2 j.2 else 0

def channelMomentMean (X : OnePhaseMatrix) (d : TwoModeQuadratureIndex → ℝ) :
    TwoModeQuadratureIndex → ℝ := (firstModeMatrix X).mulVec d

def channelMomentCovariance (X Y : OnePhaseMatrix) (V : JointPhaseMatrix) : JointPhaseMatrix :=
  firstModeMatrix X * V * (firstModeMatrix X).transpose + firstModeNoise Y

lemma first_mode_matrix_mul (X Z : OnePhaseMatrix) :
    firstModeMatrix (X*Z) = firstModeMatrix X * firstModeMatrix Z := by
  ext ⟨i,a⟩ ⟨j,b⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
    simp [firstModeMatrix,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two]

lemma first_mode_noise_add (Y Z : OnePhaseMatrix) : firstModeNoise (Y+Z)=firstModeNoise Y+firstModeNoise Z := by
  ext i j
  simp [firstModeNoise]
  split_ifs <;> simp

lemma first_mode_noise_zero : firstModeNoise 0=0 := by
  ext i j
  simp [firstModeNoise]

lemma first_mode_noise_congruence (X Y : OnePhaseMatrix) :
    firstModeNoise (X*Y*X.transpose) = firstModeMatrix X * firstModeNoise Y * (firstModeMatrix X).transpose := by
  ext ⟨i,a⟩ ⟨j,b⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
    simp [firstModeMatrix,firstModeNoise,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two]

lemma channel_moment_mean_comp (X Z : OnePhaseMatrix) (d : TwoModeQuadratureIndex → ℝ) :
    channelMomentMean X (channelMomentMean Z d) = channelMomentMean (X*Z) d := by
  simp only [channelMomentMean,first_mode_matrix_mul,Matrix.mulVec_mulVec]

lemma channel_moment_covariance_comp (XD YD XC YC : OnePhaseMatrix) (V : JointPhaseMatrix) :
    channelMomentCovariance XD YD (channelMomentCovariance XC YC V) =
      channelMomentCovariance (XD*XC) (YD+XD*YC*XD.transpose) V := by
  simp only [channelMomentCovariance,first_mode_matrix_mul,first_mode_noise_add]
  rw [first_mode_noise_congruence]
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.transpose_mul,mul_assoc]
  abel

def HasJointMomentLaw (C : FockChannel ℕ ℕ) (X Y : OnePhaseMatrix) : Prop :=
  ∀ (rho : FockDensity (ℕ × ℕ)) (he : HasFiniteFockEnergy rho.operator),
    HasFiniteFockEnergy (channelOutputDensity C rho).operator ∧
      HasFockCovariance (channelOutputDensity C rho).operator
        (channelMomentMean X (densityQuadratureMean rho he))
        (channelMomentCovariance X Y (finiteEnergyCovariance rho he))

/-- The middle state is genuinely mixed and its energy domain is first derived. -/
theorem joint_moment_law_comp (C D : FockChannel ℕ ℕ) (XC YC XD YD : OnePhaseMatrix)
    (hC : HasJointMomentLaw C XC YC) (hD : HasJointMomentLaw D XD YD) :
    HasJointMomentLaw (D.comp C) (XD*XC) (YD+XD*YC*XD.transpose) := by
  intro rho he
  obtain ⟨heC,hVC⟩ := hC rho he
  obtain ⟨heD,hVD⟩ := hD (channelOutputDensity C rho) heC
  have hm := mixed_fock_moments_unique (finite_energy_density_covariance (channelOutputDensity C rho) heC) hVC
  rw [hm.1,hm.2,channel_moment_mean_comp,channel_moment_covariance_comp] at hVD
  exact ⟨heD,hVD⟩

lemma first_mode_matrix_one : firstModeMatrix (1 : OnePhaseMatrix)=1 := by
  ext ⟨i,a⟩ ⟨j,b⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;> norm_num [firstModeMatrix]

lemma channel_moment_identity : HasJointMomentLaw (FockChannel.identity ℕ) 1 0 := by
  intro rho he
  have hd : channelOutputDensity (FockChannel.identity ℕ) rho = rho := rfl
  rw [hd]
  refine ⟨he,?_⟩
  simpa only [channelMomentMean,channelMomentCovariance,first_mode_matrix_one,first_mode_noise_zero,
    Matrix.one_mulVec,one_mul,Matrix.transpose_one,mul_one,add_zero] using finite_energy_density_covariance rho he

end Inflation.Bosonic

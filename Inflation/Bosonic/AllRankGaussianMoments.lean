import Inflation.Bosonic.IntrinsicWeylMoments
import Inflation.Bosonic.GaussianWeylAction
import Inflation.Bosonic.ChannelSourceMoments

/-! All-rank original Gaussian moment law on arbitrary finite-energy mixed inputs.
The given channel's full bounded Weyl law extends to its actual reference map.
Bounded difference quotients recover the same output's original quadrature domain
and all intrinsic moments, including singular response and noise matrices. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open FockTraceClass

def modeWeylDirection (a : JointQuadratureDirection) (s : Fin 2) : WeylSpace :=
  WithLp.toLp 2 (fun j => a (s,j))

lemma density_characteristic_joint (rho : FockDensity (ℕ × ℕ)) (a : JointQuadratureDirection) :
    densityWeylCharacteristic rho a =
      jointWeylCharacteristic (ofDensity rho) (modeWeylDirection a 0) (modeWeylDirection a 1) := rfl

lemma first_mode_weyl_pullback_system (X : OnePhaseMatrix) (a : JointQuadratureDirection) :
    modeWeylDirection (jointWeylPullback (firstModeMatrix X) a) 0 =
      oneWeylPullback X (modeWeylDirection a 0) := by
  ext j
  simp [modeWeylDirection,jointWeylPullback,firstModeMatrix,oneWeylPullback,
    Fintype.sum_prod_type,Fin.sum_univ_two]

lemma first_mode_weyl_pullback_reference (X : OnePhaseMatrix) (a : JointQuadratureDirection) :
    modeWeylDirection (jointWeylPullback (firstModeMatrix X) a) 1 = modeWeylDirection a 1 := by
  ext j
  fin_cases j <;> simp [modeWeylDirection,jointWeylPullback,firstModeMatrix,
    Fintype.sum_prod_type,Fin.sum_univ_two]

lemma joint_form_first_mode_noise (Y : OnePhaseMatrix) (a : JointQuadratureDirection) :
    jointQuadraticForm (firstModeNoise Y) a = oneCovarianceForm Y (modeWeylDirection a 0) := by
  simp [jointQuadraticForm,firstModeNoise,oneCovarianceForm,modeWeylDirection,
    Fintype.sum_prod_type,Fin.sum_univ_two]

lemma first_mode_noise_symmetric (Y : OnePhaseMatrix) (hY : Y.IsSymm) :
    ∀ i j, firstModeNoise Y i j=firstModeNoise Y j i := by
  intro i j
  by_cases hi : i.1=0 <;> by_cases hj : j.1=0 <;>
    simp [firstModeNoise,hi,hj,hY.apply i.2 j.2]

/-- Bounded characteristic transport for the SAME channel on the SAME joint input. -/
theorem actual_gaussian_joint_density_weyl (C : FockChannel ℕ ℕ) (X Y : OnePhaseMatrix)
    (hC : ActualGaussianWeylLaw C X Y) (rho : FockDensity (ℕ × ℕ)) (a : JointQuadratureDirection) :
    densityWeylCharacteristic (channelOutputDensity C rho) a =
      Complex.exp ((-jointQuadraticForm (firstModeNoise Y) a/2 : ℝ):ℂ)*
        densityWeylCharacteristic rho (jointWeylPullback (firstModeMatrix X) a) := by
  change jointWeylCharacteristic (C.tensor ℕ (ofDensity rho))
    (modeWeylDirection a 0) (modeWeylDirection a 1) = _
  rw [C.tensor_weyl_action (oneWeylPullback X)
    (fun xi => Complex.exp ((-oneCovarianceForm Y xi/2 : ℝ):ℂ)) hC,
    density_characteristic_joint,first_mode_weyl_pullback_system,first_mode_weyl_pullback_reference,
    joint_form_first_mode_noise]

/-- The genuine full mixed-input moment law follows from the all-input Weyl law.
The channel already carries complete positivity and reference compatibility.
No inverse of X or Y, original-output moments, or output convergence is used. -/
theorem actual_gaussian_weyl_joint_moment_law (C : FockChannel ℕ ℕ) (Phi : OneModeGaussianData)
    (hC : ActualGaussianWeylLaw C Phi.X Phi.Y) : HasJointMomentLaw C Phi.X Phi.Y := by
  intro rho he
  exact gaussian_weyl_transport_actual_moments rho (channelOutputDensity C rho) he
    (firstModeMatrix Phi.X) (firstModeNoise Phi.Y) (first_mode_noise_symmetric Phi.Y Phi.y_symm)
    (actual_gaussian_joint_density_weyl C Phi.X Phi.Y hC rho)

/-- Original physical Gaussian statement, valid on all response/noise ranks. -/
theorem actual_gaussian_all_rank_moment_law (C : FockChannel ℕ ℕ) (Phi : GaussianChannel1)
    (hC : ActualGaussianWeylLaw C Phi.X Phi.Y) (_hCP : Phi.Physical) :
    HasJointMomentLaw C Phi.X Phi.Y := actual_gaussian_weyl_joint_moment_law C Phi.toOneModeGaussianData hC

/-- Exact positive spectral-energy sum on every actual finite-energy mixed input. -/
theorem actual_gaussian_mixed_spectral_energy (C : FockChannel ℕ ℕ) (Phi : GaussianChannel1)
    (hC : ActualGaussianWeylLaw C Phi.X Phi.Y) (hCP : Phi.Physical)
    (rho : FockDensity (ℕ × ℕ)) (he : HasFiniteFockEnergy rho.operator) :
    HasSum (fun p => fockEnergyWeight p*fockDiagonal (channelOutputDensity C rho).operator p)
      ((∑ i : TwoModeQuadratureIndex,
        (channelMomentCovariance Phi.X Phi.Y (finiteEnergyCovariance rho he) i i +
          (channelMomentMean Phi.X (densityQuadratureMean rho he) i)^2))/2) :=
  spectral_energy_of_covariance (channelOutputDensity C rho) _ _
    (actual_gaussian_all_rank_moment_law C Phi hC hCP rho he).2

/-- The ORIGINAL source output has its finite energy and literal covariance,
including identity, singular-noise, rank-one, reset and negative-determinant cases. -/
theorem actual_gaussian_all_rank_source_moments (C : FockChannel ℕ ℕ) (Phi : GaussianChannel1)
    (hC : ActualGaussianWeylLaw C Phi.X Phi.Y) (hCP : Phi.Physical) (n : ℝ) (hn : 0 < n) :
    HasFiniteFockEnergy (C.sourceTMSVOutput n hn).val ∧
      HasFockCovariance (C.sourceTMSVOutput n hn).val 0 (tmsvOutputCovariance Phi.toOneModeGaussianData n) :=
  channel_moment_law_source C Phi.toOneModeGaussianData (actual_gaussian_all_rank_moment_law C Phi hC hCP) n hn

/-- Exact source spectral energy, retaining the original number-basis vacuum offset. -/
theorem actual_gaussian_all_rank_source_energy (C : FockChannel ℕ ℕ) (Phi : GaussianChannel1)
    (hC : ActualGaussianWeylLaw C Phi.X Phi.Y) (hCP : Phi.Physical) (n : ℝ) (hn : 0 < n) :
    HasSum (fun p : ℕ × ℕ => ((p.1:ℝ)+(p.2:ℝ)+1)*fockDiagonal (C.sourceTMSVOutput n hn).val p)
      ((∑ i : TwoModeQuadratureIndex, tmsvOutputCovariance Phi.toOneModeGaussianData n i i)/2) :=
  channel_source_spectral_energy C Phi.toOneModeGaussianData
    (actual_gaussian_all_rank_moment_law C Phi hC hCP) n hn

end Inflation.Bosonic

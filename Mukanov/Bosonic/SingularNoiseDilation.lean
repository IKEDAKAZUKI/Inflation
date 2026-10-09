import Mukanov.Bosonic.CrossShearImplementation
import Mukanov.Bosonic.PreparedDilation
import Mukanov.Bosonic.ThermalPreparation
import Mukanov.Bosonic.AllRankGaussianMoments

/-! A genuine nonzero rank-one additive-noise Gaussian channel at X=I.
Its original Fock unitary is an explicit QND shear and its environment is the
actual number vacuum. The singular noise and same mixed-output moments are
proved without a regularization or assumed Gaussian channel construction. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mukanov.Bosonic
open FockTraceClass

def crossShearEnvironmentBlock (r : ℝ) : Mat2 := !![0,0;-r,0]
def singularMomentumNoise (r : ℝ) : Mat2 := !![0,0;0,r^2/2]

def singularNoiseChannel (r : ℝ) : FockChannel ℕ ℕ :=
  preparedDilation (crossShearUnitary r) numberVacuum number_vacuum_density

lemma weyl_pullback_identity (xi : WeylSpace) : weylPullback (1 : Mat2) xi=xi := by
  ext i
  simp [weylPullback]

lemma cross_shear_system_weyl (r : ℝ) (xi : WeylSpace) :
    jointWeyl (jointWeylPullback (crossShearMatrix r) (systemWeylDirection xi)) =
      fockTensorOperator (weyl xi) (weyl (weylPullback (crossShearEnvironmentBlock r) xi)) := by
  have h0 : jointWeylAmplitude (jointWeylPullback (crossShearMatrix r) (systemWeylDirection xi)) 0 =
      weylAmplitude xi := by
    simp [jointWeylAmplitude,jointWeylPullback,crossShearMatrix,systemWeylDirection,weylAmplitude,
      Fintype.sum_prod_type,Fin.sum_univ_two]
  have h1 : jointWeylAmplitude (jointWeylPullback (crossShearMatrix r) (systemWeylDirection xi)) 1 =
      weylAmplitude (weylPullback (crossShearEnvironmentBlock r) xi) := by
    simp [jointWeylAmplitude,jointWeylPullback,crossShearMatrix,systemWeylDirection,weylAmplitude,
      weylPullback,crossShearEnvironmentBlock,Matrix.mulVec,dotProduct,Mat2.transpose,Matrix.transpose_apply,
      Fintype.sum_prod_type,Fin.sum_univ_two]
    ring
  simp only [jointWeyl,jointDisplacement,h0,h1,weyl]

/-- Bounded Heisenberg identity for an actual abstract joint implementer. -/
lemma joint_implemented_adjoint_weyl (U : JointFockUnitary) (K : JointPhaseMatrix)
    (hU : ImplementsJoint U K) (a : JointQuadratureDirection) :
    U.toLinearIsometry.toContinuousLinearMap.adjoint.comp
      ((jointWeyl a).comp U.toLinearIsometry.toContinuousLinearMap) =
        jointWeyl (jointWeylPullback K a) := by
  apply ContinuousLinearMap.ext
  intro x
  change (U : FockOperator (ℕ × ℕ)).adjoint (jointWeyl a (U x)) = _
  rw [U.adjoint_eq_symm,hU]
  change U.symm (U (jointWeyl (jointWeylPullback K a) x)) = _
  exact U.symm_apply_apply _

/-- Exact Heisenberg block action for the constructed two-mode unitary. -/
lemma cross_shear_dilation_intertwining (r : ℝ) (xi : WeylSpace) :
    (crossShearUnitary r).toLinearIsometry.toContinuousLinearMap.adjoint.comp
      ((fockTensorOperator (weyl xi) 1).comp (crossShearUnitary r).toLinearIsometry.toContinuousLinearMap) =
        fockTensorOperator (weyl (weylPullback (1 : Mat2) xi))
          (weyl (weylPullback (crossShearEnvironmentBlock r) xi)) := by
  have hs : jointWeyl (systemWeylDirection xi)=fockTensorOperator (weyl xi) 1 := by
    rw [joint_system_weyl]
    simp only [jointDisplacement,displacement_zero,weyl]
    rfl
  rw [weyl_pullback_identity]
  have hw := joint_implemented_adjoint_weyl (crossShearUnitary r) (crossShearMatrix r)
    (cross_shear_implements r) (systemWeylDirection xi)
  rw [hs,cross_shear_system_weyl] at hw
  exact hw


lemma singular_noise_pullback_square (r : ℝ) (xi : WeylSpace) :
    ‖weylPullback (crossShearEnvironmentBlock r) xi‖^2 = r^2*(xi 1)^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [weylPullback,crossShearEnvironmentBlock,Matrix.mulVec,dotProduct,Mat2.transpose,
    Matrix.transpose_apply,Fin.sum_univ_two]
  ring

lemma singular_noise_covariance_form (r : ℝ) (xi : WeylSpace) :
    oneCovarianceForm (singularMomentumNoise r) xi=r^2*(xi 1)^2/2 := by
  simp [oneCovarianceForm,singularMomentumNoise,Fin.sum_univ_two]
  ring

/-- Full complex trace-class Weyl law of the SAME constructed singular channel. -/
theorem singular_noise_channel_weyl (r : ℝ) :
    ActualGaussianWeylLaw (singularNoiseChannel r) 1 (singularMomentumNoise r) := by
  intro T xi
  change actualWeylCharacteristic ((preparedDilation (crossShearUnitary r) numberVacuum number_vacuum_density).map T) xi = _
  rw [prepared_dilation_weyl_law _ _ _ (1 : Mat2) (crossShearEnvironmentBlock r)
    (cross_shear_dilation_intertwining r),weyl_pullback_identity,one_pullback_one]
  change actualWeylCharacteristic T xi * fockTrace (numberVacuum.val * weyl (weylPullback (crossShearEnvironmentBlock r) xi)) = _
  rw [number_vacuum_weyl,singular_noise_pullback_square,singular_noise_covariance_form]
  rw [mul_comm]
  congr 1
  congr 1
  push_cast
  ring

lemma singular_momentum_noise_psd (r : ℝ) : (singularMomentumNoise r).PosSemidef := by
  have hd : singularMomentumNoise r=Matrix.diagonal (fun i : Fin 2 => if i=0 then 0 else r^2/2) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [singularMomentumNoise]
  rw [hd,Matrix.posSemidef_diagonal_iff]
  intro i
  split_ifs <;> positivity

def singularNoiseGaussianData (r : ℝ) : GaussianChannel1 where
  X := 1
  Y := singularMomentumNoise r
  y_symm := Matrix.isHermitian_iff_isSymm.mp (singular_momentum_noise_psd r).isHermitian

lemma singular_noise_gaussian_physical (r : ℝ) : (singularNoiseGaussianData r).Physical := by
  apply GaussianChannel1.noisePSD_CPScalar_implies_physical (singularNoiseGaussianData r) (singular_momentum_noise_psd r)
  simp [OneModeGaussianData.CPScalar,OneModeGaussianData.tau,OneModeGaussianData.y,
    singularNoiseGaussianData,Mat2.det]

lemma singular_momentum_noise_det (r : ℝ) : Matrix.det (singularMomentumNoise r)=0 := by
  simp [singularMomentumNoise,Matrix.det_fin_two]

lemma singular_momentum_noise_nonzero (r : ℝ) (hr : r ≠ 0) : singularMomentumNoise r ≠ 0 := by
  intro h
  have he := congrArg (fun A : Mat2 => A 1 1) h
  have hp := sq_pos_of_ne_zero hr
  norm_num [singularMomentumNoise] at he
  nlinarith

/-- A constructed nonzero singular-noise regression on arbitrary mixed inputs. -/
theorem singular_noise_actual_mixed_moments (r : ℝ) (rho : FockDensity (ℕ × ℕ))
    (he : HasFiniteFockEnergy rho.operator) :
    HasFiniteFockEnergy (channelOutputDensity (singularNoiseChannel r) rho).operator ∧
      HasFockCovariance (channelOutputDensity (singularNoiseChannel r) rho).operator
        (channelMomentMean 1 (densityQuadratureMean rho he))
        (channelMomentCovariance 1 (singularMomentumNoise r) (finiteEnergyCovariance rho he)) :=
  actual_gaussian_all_rank_moment_law _ (singularNoiseGaussianData r)
    (singular_noise_channel_weyl r) (singular_noise_gaussian_physical r) rho he

end Mukanov.Bosonic

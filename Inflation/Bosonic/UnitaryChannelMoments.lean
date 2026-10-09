import Inflation.Bosonic.ReferenceUnitary
import Inflation.Bosonic.ChannelMomentLaw
import Inflation.Bosonic.SymplecticOneMode

/-! Original intrinsic finite-energy moments for constructed one-mode
unitary channels on arbitrary mixed system-reference input densities. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open InnerProductSpace FockTraceClass

lemma unitary_reference_output_operator (U : OneFockUnitary) (rho : FockDensity (ℕ × ℕ)) :
    (channelOutputDensity (implementedOneChannel U) rho).operator =
      (fockUnitaryDensity (referenceUnitary U ℕ) rho).operator := by
  change (((referenceUnitary U ℕ : FockOperator (ℕ × ℕ)).comp rho.operator).comp
    (referenceUnitary U ℕ : FockOperator (ℕ × ℕ)).adjoint) = _
  rw [(referenceUnitary U ℕ).adjoint_eq_symm]
  exact (unitary_conjugation_comp (referenceUnitary U ℕ) rho.operator).symm

lemma affine_zero_channel_mean (X : OnePhaseMatrix) (d : TwoModeQuadratureIndex → ℝ) :
    affineQuadratureMean (firstModeMatrix X) (fun _ => 0) d = channelMomentMean X d := by
  funext i
  simp [affineQuadratureMean,channelMomentMean,Matrix.mulVec,dotProduct]

lemma transported_covariance_matrix (K V : JointPhaseMatrix) :
    transportedFockCovariance K V = K*V*K.transpose := by
  ext i j
  simp only [transportedFockCovariance,Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul]
  rw [Finset.sum_comm]

lemma unitary_channel_covariance_matrix (X : OnePhaseMatrix) (V : JointPhaseMatrix) :
    transportedFockCovariance (firstModeMatrix X) V = channelMomentCovariance X 0 V := by
  rw [transported_covariance_matrix]
  simp only [channelMomentCovariance,first_mode_noise_zero,add_zero]

/-- Finite output energy precedes covariance identification for every mixed input. -/
theorem implemented_unitary_moment_law (U : OneFockUnitary) (M : OnePhaseMatrix)
    (hU : ImplementsOne U M) : HasJointMomentLaw (implementedOneChannel U) M 0 := by
  intro rho he
  have hW := reference_unitary_joint_law U M hU
  have h := unitary_weyl_finite_energy_covariance rho he (referenceUnitary U ℕ)
    (firstModeMatrix M) (fun _ => 0)
    (by simpa only [ImplementsJoint,mul_zero,Finset.sum_const_zero,Complex.ofReal_zero,mul_zero,
      Complex.exp_zero,one_smul] using hW)
  rw [← unitary_reference_output_operator,affine_zero_channel_mean,unitary_channel_covariance_matrix] at h
  exact h

/-- Its Hilbert implementer and Weyl law have already been constructed from det M=1. -/
theorem symplectic_one_moment_law (M : OnePhaseMatrix) (hM : Matrix.det M=1) :
    HasJointMomentLaw (symplecticOneChannel M hM) M 0 :=
  implemented_unitary_moment_law _ M (symplectic_one_implements M hM)

end Inflation.Bosonic

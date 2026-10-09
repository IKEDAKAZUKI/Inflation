import Mukanov.Bosonic.AllRankPreparedMoments
import Mukanov.Bosonic.PhysicalCovariancePositive

/-! Positive real covariance geometry for the same all-rank Gaussian outputs.
The domains and covariance identifications precede use of canonical uncertainty.
Real positivity after momentum reversal does not assert positivity of PT. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mukanov.Bosonic
open FockTraceClass
open scoped ComplexOrder

lemma reference_momentum_flip_square : referenceMomentumFlip*referenceMomentumFlip=1 := by
  ext ⟨s,i⟩ ⟨t,j⟩
  fin_cases s <;> fin_cases i <;> fin_cases t <;> fin_cases j <;>
    norm_num [referenceMomentumFlip,referenceMomentumSign,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two]

lemma reference_pt_covariance_det (V : JointPhaseMatrix) :
    Matrix.det (referencePTCovariance V)=Matrix.det V := by
  have hd := congrArg Matrix.det reference_momentum_flip_square
  simp only [Matrix.det_mul,Matrix.det_one] at hd
  rw [reference_pt_covariance_matrix,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
  calc
    _ = (Matrix.det referenceMomentumFlip*Matrix.det referenceMomentumFlip)*Matrix.det V := by ring
    _ = Matrix.det V := by rw [hd,one_mul]

/-- The actual covariance stays strictly positive even when X or Y is singular. -/
theorem actual_gaussian_source_covariance_positive (C : FockChannel ℕ ℕ) (Phi : GaussianChannel1)
    (hC : ActualGaussianWeylLaw C Phi.X Phi.Y) (hCP : Phi.Physical) (n : ℝ) (hn : 0 < n) :
    (tmsvOutputCovariance Phi.toOneModeGaussianData n).PosDef ∧
      (referencePTCovariance (tmsvOutputCovariance Phi.toOneModeGaussianData n)).PosDef := by
  obtain ⟨he,hV⟩ := actual_gaussian_all_rank_source_moments C Phi hC hCP n hn
  have hp := mixed_fock_covariance_posDef (channelOutputDensity C (sourceTMSV n hn)) he hV
  exact ⟨hp,reference_pt_real_covariance_posDef hp⟩

/-- Both real determinants are positive and equal for the same actual output. -/
theorem actual_gaussian_source_reversed_determinant (C : FockChannel ℕ ℕ) (Phi : GaussianChannel1)
    (hC : ActualGaussianWeylLaw C Phi.X Phi.Y) (hCP : Phi.Physical) (n : ℝ) (hn : 0 < n) :
    0 < Matrix.det (tmsvOutputCovariance Phi.toOneModeGaussianData n) ∧
      0 < Matrix.det (referencePTCovariance (tmsvOutputCovariance Phi.toOneModeGaussianData n)) ∧
      Matrix.det (referencePTCovariance (tmsvOutputCovariance Phi.toOneModeGaussianData n)) =
        Matrix.det (tmsvOutputCovariance Phi.toOneModeGaussianData n) := by
  have h := actual_gaussian_source_covariance_positive C Phi hC hCP n hn
  exact ⟨h.1.det_pos,h.2.det_pos,reference_pt_covariance_det _⟩

/-- Same positive-h_S-prepared output, throughout all-rank and NPT regions. -/
theorem actual_hamiltonian_source_covariance_positive (C : FockChannel ℕ ℕ) (Phi : GaussianChannel1)
    (hC : ActualGaussianWeylLaw C Phi.X Phi.Y) (hCP : Phi.Physical)
    (h : Mat2) (hh : h.PosDef) (n : ℝ) (hn : 0 < n) :
    (tmsvOutputCovariance (hamiltonianInputGaussianData Phi h).toOneModeGaussianData n).PosDef ∧
      (referencePTCovariance (tmsvOutputCovariance (hamiltonianInputGaussianData Phi h).toOneModeGaussianData n)).PosDef :=
  actual_gaussian_source_covariance_positive _ _ (hamiltonian_input_gaussian_weyl C Phi hC h hh)
    (hamiltonian_input_gaussian_physical Phi hCP h hh) n hn

/-- Original full covariance, uncertainty and reversed real positivity hold together.
The PT operator's sign remains an independent entanglement diagnostic. -/
theorem actual_gaussian_source_physical_geometry (C : FockChannel ℕ ℕ) (Phi : GaussianChannel1)
    (hC : ActualGaussianWeylLaw C Phi.X Phi.Y) (hCP : Phi.Physical) (n : ℝ) (hn : 0 < n) :
    HasFiniteFockEnergy (C.sourceTMSVOutput n hn).val ∧
      HasFockCovariance (C.sourceTMSVOutput n hn).val 0 (tmsvOutputCovariance Phi.toOneModeGaussianData n) ∧
      (fockUncertaintyMatrix (tmsvOutputCovariance Phi.toOneModeGaussianData n)).PosSemidef ∧
      (referencePTCovariance (tmsvOutputCovariance Phi.toOneModeGaussianData n)).PosDef := by
  obtain ⟨he,hV⟩ := actual_gaussian_all_rank_source_moments C Phi hC hCP n hn
  exact ⟨he,hV,mixed_fock_quantum_uncertainty (channelOutputDensity C (sourceTMSV n hn)) he hV,
    (actual_gaussian_source_covariance_positive C Phi hC hCP n hn).2⟩

end Mukanov.Bosonic

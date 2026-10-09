import Mukanov.Bosonic.SignedGaussianCharacteristic
import Mukanov.Bosonic.HamiltonianPreparation

/-! The actual one-mode reference marginal and its operator-square trace.
The covariance normalization and its Hilbert unitary are constructed from the
original positive covariance, including off-diagonal entries. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mukanov.Bosonic
open FockTraceClass
open scoped ComplexOrder

theorem one_mode_signed_gaussian_squared_weight_sum (nu : ℝ) (hn : 0 < nu) :
    HasSum (fun k => (signedGaussianWeight nu k)^2) (1/(2*nu)) := by
  have hr := signed_gaussian_ratio_range hn
  have hrr : (signedGaussianRatio nu)^2 < 1 := by nlinarith
  have hs := (hasSum_geometric_of_lt_one (sq_nonneg (signedGaussianRatio nu)) hrr).mul_left
    ((2/(2*nu+1))^2)
  have hv : ((2/(2*nu+1))^2)/(1-(signedGaussianRatio nu)^2)=1/(2*nu) := by
    apply (div_eq_div_iff (by linarith : 1-(signedGaussianRatio nu)^2 ≠ 0)
      (by positivity : 2*nu ≠ 0)).mpr
    unfold signedGaussianRatio
    field_simp
    ring
  convert! hs using 1
  · funext k
    simp only [signedGaussianWeight,mul_pow]
    rw [← pow_mul,← pow_mul]
    congr 1
    exact congrArg (fun m : ℕ => (signedGaussianRatio nu)^m) (Nat.mul_comm k 2)
  · exact hv.symm

theorem signed_gaussian_square_trace (nu : ℝ) (hn : 0 < nu) :
    0 ≤ signedGaussianOperator nu*signedGaussianOperator nu ∧
      IsFockTraceClass (signedGaussianOperator nu*signedGaussianOperator nu) ∧
      fockTrace (signedGaussianOperator nu*signedGaussianOperator nu)=((1/(2*nu):ℝ):ℂ) := by
  have ha := signed_gaussian_weight_summable hn
  have hs := one_mode_signed_gaussian_squared_weight_sum nu hn
  have he : signedGaussianOperator nu*signedGaussianOperator nu=
      diagonalOperator (fun k => (signedGaussianWeight nu k)^2) := by
    change diagonalOperator (signedGaussianWeight nu)*diagonalOperator (signedGaussianWeight nu)=_
    apply operator_ext_ket
    intro j
    rw [signed_diagonal_ket (fun k => (signedGaussianWeight nu k)^2) hs.summable j]
    simp only [ContinuousLinearMap.mul_apply,signed_diagonal_ket _ ha,map_smul,
      smul_smul,Complex.ofReal_pow,pow_two,Complex.ofReal_mul]
  rw [he]
  refine ⟨diagonal_operator_nonneg _ hs.summable (fun k => sq_nonneg _),
    (signed_diagonal_trace_class_norm _ hs.summable).1,?_⟩
  rw [(signed_diagonal_trace _ hs.summable).2,hs.tsum_eq]

/-- Purity of the same actual one-mode density, with no supplied implementer or spectrum. -/
theorem actual_one_mode_gaussian_purity (rho : FockDensity ℕ) (V : Mat2) (hV : V.PosDef)
    (hW : ∀ xi : WeylSpace, fockTrace (rho.operator*weyl xi)=
      Complex.exp ((-oneCovarianceForm V xi/2 : ℝ):ℂ)) :
    IsFockTraceClass (rho.operator*rho.operator) ∧
      fockTrace (rho.operator*rho.operator)=((1/(2*Real.sqrt (Matrix.det V)):ℝ):ℂ) := by
  let S := inputHamiltonianPreparationMatrix V
  have hS : Matrix.det S=1 := input_hamiltonian_preparation_det V hV
  let U := symplecticOneUnitary S hS
  have hU : ImplementsOne U S := symplectic_one_implements S hS
  let nu := inputHamiltonianFrequency V
  have hn : 0 < nu := input_hamiltonian_frequency_pos V hV
  have hD : S*V*Matrix.transpose S=nu • (1 : Mat2) := by
    change inputHamiltonianPreparationMatrix V*V*(inputHamiltonianPreparationMatrix V).transpose=_
    rw [input_hamiltonian_preparation_symmetric]
    simpa only [input_hamiltonian_preparation_symmetric] using input_hamiltonian_canonical_congruence V hV
  let T := (implementedOneChannel U).map (ofDensity rho)
  have hT (xi : WeylSpace) : fockTrace (T.val*weyl xi)=Complex.exp ((-nu*‖xi‖^2/2 : ℝ):ℂ) := by
    rw [implemented_one_channel_weyl U S hU]
    change fockTrace (rho.operator*weyl (oneWeylPullback S xi))=Complex.exp ((-nu*‖xi‖^2/2 : ℝ):ℂ)
    rw [hW,← one_covariance_form_congruence,hD,one_covariance_form_scalar]
    simp only [neg_mul]
  have hdiag := signed_gaussian_characteristic_unique nu hn T hT
  have hval : T.val=fockUnitaryChannel U rho.operator := by
    apply ContinuousLinearMap.ext
    intro x
    change U (rho.operator ((U : FockOperator ℕ).adjoint x))=U (rho.operator (U.symm x))
    rw [U.adjoint_eq_symm]
    rfl
  rw [hval] at hdiag
  have he : fockUnitaryChannel U (rho.operator*rho.operator)=
      signedGaussianOperator nu*signedGaussianOperator nu := by rw [map_mul,hdiag]
  have hp := signed_gaussian_square_trace nu hn
  have htc : IsFockTraceClass (rho.operator*rho.operator) := by
    apply (fock_unitary_trace_class U _).1.mp
    rw [he]
    exact hp.2.1
  have hpositive : 0 ≤ rho.operator*rho.operator := by
    have hh := map_nonneg (fockUnitaryChannel U).symm hp.1
    rw [← he,(fockUnitaryChannel U).symm_apply_apply] at hh
    exact hh
  refine ⟨htc,?_⟩
  rw [← fock_unitary_positive_trace U _ hpositive htc,he,hp.2.2]
  rfl

end Mukanov.Bosonic

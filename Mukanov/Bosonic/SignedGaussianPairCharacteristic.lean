import Mukanov.Bosonic.SignedGaussianCharacteristic

/-! The two signed spectral factors have their actual product characteristic.
Characteristic uniqueness identifies this original operator before its already
proved trace norm is applied. No physical-output Williamson identification is assumed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mukanov.Bosonic
open InnerProductSpace FockTraceClass

lemma fock_tensor_operator_mul {ι κ : Type*} (A C : FockOperator ι) (B D : FockOperator κ) :
    fockTensorOperator A B * fockTensorOperator C D = fockTensorOperator (A*C) (B*D) := by
  classical
  apply operator_ext_ket
  rintro ⟨i,j⟩
  rw [← fock_product_kets i j]
  simp only [ContinuousLinearMap.mul_apply,fock_tensor_product]

lemma fock_tensor_trace_product {ι κ : Type*} (A : FockOperator ι) (B : FockOperator κ)
    (hA : IsFockTraceClass A) (hB : IsFockTraceClass B) :
    fockTrace (fockTensorOperator A B) = fockTrace A * fockTrace B := by
  classical
  have hs := fock_trace_diagonal_summable A hA
  have ht := fock_trace_diagonal_summable B hB
  have hp := summable_mul_of_summable_norm hs.norm ht.norm
  have he (p : ι × κ) : inner ℂ (ket p) (fockTensorOperator A B (ket p)) =
      inner ℂ (ket p.1) (A (ket p.1)) * inner ℂ (ket p.2) (B (ket p.2)) := by
    rw [← fock_product_kets p.1 p.2,fock_tensor_product,fock_product_inner]
  simp only [fockTrace,he]
  exact (hs.tsum_mul_tsum ht hp).symm

/-- Equality in the original number-basis operator space. -/
theorem signed_gaussian_pair_tensor (nu mu : ℝ) (hn : 0 < nu) (hm : 0 < mu) :
    signedGaussianPair nu mu = fockTensorOperator (signedGaussianOperator nu) (signedGaussianOperator mu) := by
  have hs := signed_gaussian_weight_summable hn
  have ht := signed_gaussian_weight_summable hm
  have hp := summable_mul_of_summable_norm hs.norm ht.norm
  apply operator_ext_ket
  rintro ⟨i,j⟩
  rw [signedGaussianPair,signed_diagonal_ket _ hp,← fock_product_kets i j,fock_tensor_product]
  simp only [signedGaussianOperator,signed_diagonal_ket _ hs,signed_diagonal_ket _ ht,
    fock_product_smul_left,fock_product_smul_right,smul_smul,Complex.ofReal_mul,mul_comm]

/-- Both spectral parameters range over all strictly positive real values. -/
theorem signed_gaussian_pair_weyl_characteristic (nu mu : ℝ) (hn : 0 < nu) (hm : 0 < mu)
    (xi zeta : WeylSpace) :
    fockTrace (signedGaussianPair nu mu * fockTensorOperator (weyl xi) (weyl zeta)) =
      Complex.exp ((-nu*‖xi‖^2/2-mu*‖zeta‖^2/2 : ℝ):ℂ) := by
  rw [signed_gaussian_pair_tensor nu mu hn hm,fock_tensor_operator_mul,
    fock_tensor_trace_product _ _
      (fock_trace_class_right_ideal _ _ (signed_gaussian_operator_trace_norm hn).2.1).1
      (fock_trace_class_right_ideal _ _ (signed_gaussian_operator_trace_norm hm).2.1).1,
    signed_gaussian_weyl_characteristic nu hn,signed_gaussian_weyl_characteristic mu hm,
    ← Complex.exp_add]
  congr 1
  push_cast
  ring

def signedGaussianPairTraceClass (nu mu : ℝ) (hn : 0 < nu) (hm : 0 < mu) : FockTraceClass (ℕ × ℕ) :=
  ⟨signedGaussianPair nu mu,(signed_gaussian_pair_trace_norm hn hm).2.1⟩

/-- The same Gaussian characteristic determines the same signed spectral pair. -/
theorem signed_gaussian_pair_characteristic_unique (nu mu : ℝ) (hn : 0 < nu) (hm : 0 < mu)
    (T : FockTraceClass (ℕ × ℕ))
    (hT : ∀ xi zeta : WeylSpace, jointWeylCharacteristic T xi zeta =
      Complex.exp ((-nu*‖xi‖^2/2-mu*‖zeta‖^2/2 : ℝ):ℂ)) : T.val=signedGaussianPair nu mu := by
  have he : T=signedGaussianPairTraceClass nu mu hn hm := by
    apply joint_weyl_characteristic_injective
    funext xi zeta
    rw [hT,joint_weyl_characteristic_trace]
    exact (signed_gaussian_pair_weyl_characteristic nu mu hn hm xi zeta).symm
  exact congrArg Subtype.val he

/-- Identification by the proved characteristic legitimately transfers the
pre-existing exact signed trace norm to this very trace-class operator. -/
theorem signed_gaussian_pair_identified_log_norm (nu mu : ℝ) (hn : 0 < nu) (hm : 0 < mu)
    (T : FockTraceClass (ℕ × ℕ))
    (hT : ∀ xi zeta : WeylSpace, jointWeylCharacteristic T xi zeta =
      Complex.exp ((-nu*‖xi‖^2/2-mu*‖zeta‖^2/2 : ℝ):ℂ)) :
    Real.log ‖T‖=max 0 (-Real.log (2*nu))+max 0 (-Real.log (2*mu)) := by
  change Real.log (fockTraceNorm T.val)=_
  rw [signed_gaussian_pair_characteristic_unique nu mu hn hm T hT]
  exact signed_gaussian_pair_log_norm hn hm

end Mukanov.Bosonic

import Inflation.Bosonic.PreparedKrausPurification
import Inflation.Bosonic.AffineCovarianceTransport

/-! Hilbert--Schmidt Gram identities after the same environment reduction.
Absolute summability and Parseval precede every double-sum rearrangement. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace
open scoped ComplexOrder ENNReal
open FockTraceClass

lemma prepared_family_square_summable {ι ε κ α : Type}
    (U : FockSpace (ι × ε) ≃ₗᵢ[ℂ] FockSpace (ι × ε))
    (x : FockSpace (ι × κ)) (Q : FockSpace α →L[ℂ] FockSpace ε)
    (hQ : IsFockHilbertSchmidt Q) :
    Summable (fun p : α × ε => ‖fockSlice p.2 (preparedJointVector U x (Q (ket p.1)))‖^2) := by
  apply sliced_family_square_summable (fun a => preparedJointVector U x (Q (ket a)))
  simpa only [prepared_joint_vector_norm, mul_pow] using hQ.mul_left (‖x‖^2)

def preparedFamilyFactor {ι ε κ α : Type}
    (U : FockSpace (ι × ε) ≃ₗᵢ[ℂ] FockSpace (ι × ε))
    (x : FockSpace (ι × κ)) (Q : FockSpace α →L[ℂ] FockSpace ε)
    (hQ : IsFockHilbertSchmidt Q) : FockSpace (α × ε) →L[ℂ] FockSpace (ι × κ) :=
  fockColumnOperator (fun p => fockSlice p.2 (preparedJointVector U x (Q (ket p.1))))
    (prepared_family_square_summable U x Q hQ)

@[simp] lemma prepared_family_factor_column {ι ε κ α : Type}
    (U : FockSpace (ι × ε) ≃ₗᵢ[ℂ] FockSpace (ι × ε))
    (x : FockSpace (ι × κ)) (Q : FockSpace α →L[ℂ] FockSpace ε)
    (hQ : IsFockHilbertSchmidt Q) (p : α × ε) :
    preparedFamilyFactor U x Q hQ (ket p) =
      fockSlice p.2 (preparedJointVector U x (Q (ket p.1))) :=
  fock_column_operator_ket _ _ p

lemma prepared_family_factor_hs {ι ε κ α : Type}
    (U : FockSpace (ι × ε) ≃ₗᵢ[ℂ] FockSpace (ι × ε))
    (x : FockSpace (ι × κ)) (Q : FockSpace α →L[ℂ] FockSpace ε)
    (hQ : IsFockHilbertSchmidt Q) :
    IsFockHilbertSchmidt (preparedFamilyFactor U x Q hQ) :=
  fock_column_operator_hs _ _

/-- Full complex raw Grams, including off-diagonal system--reference entries. -/
theorem prepared_family_factor_gram {ι ε κ α : Type}
    (U : FockSpace (ι × ε) ≃ₗᵢ[ℂ] FockSpace (ι × ε))
    (x y : FockSpace (ι × κ)) (Q P : FockSpace α →L[ℂ] FockSpace ε)
    (hQ : IsFockHilbertSchmidt Q) (hP : IsFockHilbertSchmidt P) :
    fockHSInner (preparedFamilyFactor U x Q hQ) (preparedFamilyFactor U y P hP) =
      inner ℂ x y * fockHSInner Q P := by
  have h := hs_inner_summable _ _ (prepared_family_factor_hs U x Q hQ)
    (prepared_family_factor_hs U y P hP)
  simp only [prepared_family_factor_column] at h
  have hf := h.hasSum.prod_fiberwise (fun a => fock_slice_inner_sum
    (preparedJointVector U x (Q (ket a))) (preparedJointVector U y (P (ket a))))
  have hr := (hs_inner_summable Q P hQ hP).hasSum.mul_left (inner ℂ x y)
  simp only [prepared_joint_vector_inner] at hf
  simpa only [fockHSInner, prepared_family_factor_column] using hf.unique hr

lemma prepared_family_sqrt_factorization {ι ε κ : Type}
    (U : FockSpace (ι × ε) ≃ₗᵢ[ℂ] FockSpace (ι × ε))
    (sigma : FockTraceClass ε) (hsigma : IsDensity sigma)
    (x : FockSpace (ι × κ))
    (hQ : IsFockHilbertSchmidt (CFC.sqrt sigma.val)) :
    ((preparedDilation U sigma hsigma).tensor κ (rankOneOp x x)).val =
      (preparedFamilyFactor U x (CFC.sqrt sigma.val) hQ).comp
        (preparedFamilyFactor U x (CFC.sqrt sigma.val) hQ).adjoint :=
  prepared_purification_factorization U sigma hsigma x

end Inflation.Bosonic

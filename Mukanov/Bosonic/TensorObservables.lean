import Mukanov.Bosonic.FockReindex
import Mukanov.Bosonic.FockAmplification
import Mukanov.Bosonic.TracePairing
import Mukanov.Bosonic.ReferenceBlocks

/-! Concrete bounded tensor observables and trace-class weighted reductions.
All identities hold for arbitrary complex trace-class inputs. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Mukanov.Bosonic
open Filter Topology InnerProductSpace
open scoped ComplexOrder ENNReal

@[simp] lemma fock_slice_product {ι κ : Type*} (e : κ)
    (x : FockSpace ι) (y : FockSpace κ) :
    fockSlice e (fockProduct x y) = y e • x := by
  apply lp.ext
  funext i
  simp only [fock_slice_apply, fock_product_apply, lp.coeFn_smul,
    Pi.smul_apply, smul_eq_mul, mul_comm]

@[simp] lemma fock_amplify_product {ι κ : Type*} (A : FockOperator ι)
    (x : FockSpace ι) (y : FockSpace κ) :
    fockAmplifyOperator A (fockProduct x y) = fockProduct (A x) y := by
  apply lp.ext
  funext p
  rcases p with ⟨i,e⟩
  simp only [fock_amplify_apply, fock_slice_product, map_smul,
    lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, fock_product_apply, mul_comm]

lemma fock_product_inner {ι κ : Type*} (u v : FockSpace ι) (r s : FockSpace κ) :
    inner ℂ (fockProduct u r) (fockProduct v s) = inner ℂ u v * inner ℂ r s := by
  have h := fock_slice_inner_sum (fockProduct u r) (fockProduct v s)
  have hr0 : HasSum (fun e : κ => inner ℂ (r e) (s e)) (inner ℂ r s) :=
    (lp.summable_inner r s).hasSum
  have hr := hr0.mul_left (inner ℂ u v)
  apply h.unique
  apply hr.congr_fun
  intro e
  simp only [fock_slice_product, inner_smul_left, inner_smul_right, RCLike.inner_apply]
  ring

/-- The actual reference action, built by coordinate exchange and A tensor I. -/
def fockReferenceOperator {ι κ : Type*} (B : FockOperator κ) : FockOperator (ι × κ) :=
  fockSwap.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((fockAmplifyOperator B).comp fockSwap.toContinuousLinearEquiv.toContinuousLinearMap)

@[simp] lemma fock_reference_product {ι κ : Type*} (B : FockOperator κ)
    (x : FockSpace ι) (y : FockSpace κ) :
    fockReferenceOperator B (fockProduct x y) = fockProduct x (B y) := by
  change fockSwap.symm (fockAmplifyOperator B (fockSwap (fockProduct x y))) = _
  rw [fock_swap_product, fock_amplify_product, fock_swap_symm_product]

def fockTensorOperator {ι κ : Type*} (A : FockOperator ι) (B : FockOperator κ) :
    FockOperator (ι × κ) := fockAmplifyOperator A * fockReferenceOperator B

@[simp] theorem fock_tensor_product {ι κ : Type*} (A : FockOperator ι) (B : FockOperator κ)
    (x : FockSpace ι) (y : FockSpace κ) :
    fockTensorOperator A B (fockProduct x y) = fockProduct (A x) (B y) := by
  simp only [fockTensorOperator, ContinuousLinearMap.mul_apply,
    fock_reference_product, fock_amplify_product]

@[simp] theorem fock_tensor_one {ι κ : Type*} (A : FockOperator ι) :
    fockTensorOperator A (1 : FockOperator κ) = fockAmplifyOperator A := by
  apply operator_ext_ket
  rintro ⟨i,e⟩
  rw [← fock_product_kets i e]
  simp only [fock_tensor_product, ContinuousLinearMap.one_apply, fock_amplify_product]

/-- The two independently acting bounded factors commute. -/
theorem fock_tensor_commute {ι κ : Type*} (A : FockOperator ι) (B : FockOperator κ) :
    fockAmplifyOperator A * fockReferenceOperator B =
      fockReferenceOperator B * fockAmplifyOperator A := by
  apply operator_ext_ket
  rintro ⟨i,e⟩
  rw [← fock_product_kets i e]
  simp only [ContinuousLinearMap.mul_apply, fock_reference_product, fock_amplify_product]

namespace FockTraceClass

def swapFactors {ι κ : Type*} : FockTraceClass (ι × κ) →L[ℂ] FockTraceClass (κ × ι) :=
  isometryPush fockSwap.toLinearIsometry

@[simp] lemma swap_factors_rankOne {ι κ : Type*} (u v : FockSpace (ι × κ)) :
    swapFactors (rankOneOp u v) = rankOneOp (fockSwap u) (fockSwap v) :=
  isometryPush_rankOne _ _ _

/-- A partial trace weighted by a fixed bounded system observable. -/
def weightedReference {ι κ : Type*} (A : FockOperator ι) :
    FockTraceClass (ι × κ) →L[ℂ] FockTraceClass κ :=
  partialTrace.comp (swapFactors.comp (sandwich (fockAmplifyOperator A) 1))

lemma partial_trace_product_dyad {ι κ : Type*} (u v : FockSpace ι) (r s : FockSpace κ) :
    partialTrace (rankOneOp (fockProduct u r) (fockProduct v s)) =
      (inner ℂ s r) • rankOneOp u v := by
  have hp := partial_trace_rankOne (fockProduct u r) (fockProduct v s)
  have hs0 : HasSum (fun e : κ => inner ℂ (s e) (r e)) (inner ℂ s r) :=
    (lp.summable_inner s r).hasSum
  have hs := hs0.smul_const (rankOneOp u v)
  apply hp.unique
  apply hs.congr_fun
  intro e
  simp only [fock_slice_product, rankOneOp_smul_left, rankOneOp_smul_right,
    smul_smul, RCLike.inner_apply]
  congr 1
  change star (s e) * r e = r e * star (s e)
  ring

@[simp] lemma weighted_reference_product_dyad {ι κ : Type*} (A : FockOperator ι)
    (u v : FockSpace ι) (r s : FockSpace κ) :
    weightedReference A (rankOneOp (fockProduct u r) (fockProduct v s)) =
      (inner ℂ v (A u)) • rankOneOp r s := by
  simp only [weightedReference, ContinuousLinearMap.comp_apply, sandwich_rankOne,
    ContinuousLinearMap.adjoint_one, ContinuousLinearMap.one_apply, fock_amplify_product,
    swap_factors_rankOne, fock_swap_product, partial_trace_product_dyad]

/-- Genuine trace-class reduction duality, including off-diagonal coherences. -/
theorem weighted_reference_pairing {ι κ : Type*} (A : FockOperator ι) (B : FockOperator κ) :
    (boundedPairing B).comp (weightedReference A) = boundedPairing (fockTensorOperator A B) := by
  apply trace_map_ext_matrix_units
  rintro ⟨i,e⟩ ⟨j,f⟩
  rw [← fock_product_kets i e, ← fock_product_kets j f]
  simp only [ContinuousLinearMap.comp_apply, weighted_reference_product_dyad, map_smul]
  simp only [boundedPairing, ContinuousLinearMap.comp_apply, sandwich_rankOne,
    ContinuousLinearMap.adjoint_one, ContinuousLinearMap.one_apply, rankOneOp_trace,
    fock_tensor_product, fock_product_inner, smul_eq_mul]

/-- Tensor pairing with a fixed off-diagonal reference factor. -/
theorem tensor_pairing_cross_product {ι κ : Type*} (A : FockOperator ι)
    (B : FockOperator κ) (y z : FockSpace κ) (T : FockTraceClass ι) :
    boundedPairing (fockTensorOperator A B) (rightCrossProduct y z T) =
      inner ℂ z (B y) * boundedPairing A T := by
  have he : (boundedPairing (fockTensorOperator A B)).comp (rightCrossProduct y z) =
      inner ℂ z (B y) • boundedPairing A := by
    apply trace_map_ext_matrix_units
    intro i j
    simp only [ContinuousLinearMap.comp_apply, right_cross_product_rankOne,
      ContinuousLinearMap.smul_apply, boundedPairing, sandwich_rankOne,
      ContinuousLinearMap.adjoint_one, ContinuousLinearMap.one_apply,
      rankOneOp_trace, fock_tensor_product, fock_product_inner, smul_eq_mul]
    ring
  exact congrArg (fun L : FockTraceClass ι →L[ℂ] ℂ => L T) he

end FockTraceClass
end Mukanov.Bosonic

import Inflation.Bosonic.TraceMatrixUnits
import Inflation.Bosonic.LocalChannels

/-! Off-diagonal reference factors and actual trace-class block maps.
Polarization retains complex coherences, not merely diagonal products. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace
open scoped ComplexOrder ENNReal
namespace FockTraceClass

def rightCrossProduct {ι κ : Type*} (y z : FockSpace κ) :
    FockTraceClass ι →L[ℂ] FockTraceClass (ι × κ) :=
  sandwich (fockRightEmbed y) (fockRightEmbed z).adjoint

@[simp] lemma right_cross_product_rankOne {ι κ : Type*}
    (y z : FockSpace κ) (u v : FockSpace ι) :
    rightCrossProduct y z (rankOneOp u v) = rankOneOp (fockProduct u y) (fockProduct v z) := by
  simp only [rightCrossProduct,sandwich_rankOne,
    ContinuousLinearMap.adjoint_adjoint,fock_right_embed_apply]

lemma right_cross_product_coefficient {ι κ : Type*} (y z : FockSpace κ)
    (T : FockTraceClass ι) (a b : ι) (r s : κ) :
    inner ℂ (ket (a,r)) ((rightCrossProduct y z T).val (ket (b,s))) =
      (star (z s)*y r)*inner ℂ (ket a) (T.val (ket b)) := by
  change inner ℂ (ket (a,r)) (fockRightEmbed y (T.val ((fockRightEmbed z).adjoint (ket (b,s))))) = _
  rw [right_embed_adjoint_ket,map_smul,map_smul,inner_smul_right]
  simp only [ket_inner,fock_right_embed_apply,fock_product_apply]
  ring

/-- Complex polarization of a reference factor, valid for arbitrary local T. -/
theorem right_cross_product_polarization {ι κ : Type*} (y z : FockSpace κ)
    (T : FockTraceClass ι) :
    rightCrossProduct y z T = (1/4 : ℂ) •
      (rightProduct (y+z) T - rightProduct (y-z) T +
        Complex.I • rightProduct (y+Complex.I • z) T -
        Complex.I • rightProduct (y-Complex.I • z) T) := by
  apply Subtype.ext
  apply operator_ext_ket
  rintro ⟨b,s⟩
  apply lp.ext
  funext p
  rcases p with ⟨a,r⟩
  suffices he : inner ℂ (ket (a,r)) ((rightCrossProduct y z T).val (ket (b,s))) =
    inner ℂ (ket (a,r)) (((1/4 : ℂ) •
      (rightProduct (y+z) T - rightProduct (y-z) T +
        Complex.I • rightProduct (y+Complex.I • z) T -
        Complex.I • rightProduct (y-Complex.I • z) T)).val (ket (b,s))) by
    simpa only [ket_inner] using he
  simp only [right_cross_product_coefficient,val_smul,val_add,val_sub,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,
    inner_smul_right,inner_add_right,inner_sub_right,right_product_coefficient]
  simp only [lp.coeFn_add,lp.coeFn_sub,lp.coeFn_smul,Pi.add_apply,Pi.sub_apply,
    Pi.smul_apply,smul_eq_mul,star_add,star_sub,star_mul]
  apply Complex.ext <;> norm_num [Complex.mul_re,Complex.mul_im,Complex.star_def] <;> ring

/-- Extract the (r,s) reference block as an actual trace-class operator. -/
def referenceBlock {ι κ : Type*} (r s : κ) :
    FockTraceClass (ι × κ) →L[ℂ] FockTraceClass ι :=
  sandwich (fockRightEmbed (ket r)).adjoint (fockRightEmbed (ket s))

lemma reference_block_coefficient {ι κ : Type*} (r s : κ)
    (T : FockTraceClass (ι × κ)) (a b : ι) :
    inner ℂ (ket a) ((referenceBlock r s T).val (ket b)) =
      inner ℂ (ket (a,r)) (T.val (ket (b,s))) := by
  change inner ℂ (ket a) ((fockRightEmbed (ket r)).adjoint
    (T.val (fockRightEmbed (ket s) (ket b)))) = _
  rw [ContinuousLinearMap.adjoint_inner_right,fock_right_embed_apply,
    fock_right_embed_apply,fock_product_kets,fock_product_kets]

lemma reference_block_cross_product {ι κ : Type*} (r s : κ)
    (y z : FockSpace κ) (T : FockTraceClass ι) :
    referenceBlock r s (rightCrossProduct y z T) = (star (z s)*y r) • T := by
  apply Subtype.ext
  apply operator_ext_ket
  intro b
  apply lp.ext
  funext a
  suffices he : inner ℂ (ket a) ((referenceBlock r s (rightCrossProduct y z T)).val (ket b)) =
    inner ℂ (ket a) (((star (z s)*y r) • T).val (ket b)) by
    simpa only [ket_inner] using he
  simp only [reference_block_coefficient,right_cross_product_coefficient,val_smul,
    ContinuousLinearMap.smul_apply,inner_smul_right]

/-- Literal partial transpose exchanges the two trace-class reference blocks. -/
lemma reference_block_pt {ι κ : Type*} (T S : FockTraceClass (ι × κ))
    (hPT : HasReferencePartialTranspose T.val S.val) (r s : κ) :
    referenceBlock r s S = referenceBlock s r T := by
  apply Subtype.ext
  apply operator_ext_ket
  intro b
  apply lp.ext
  funext a
  suffices he : inner ℂ (ket a) ((referenceBlock r s S).val (ket b)) =
    inner ℂ (ket a) ((referenceBlock s r T).val (ket b)) by
    simpa only [ket_inner] using he
  rw [reference_block_coefficient,reference_block_coefficient]
  exact hPT a b r s

end FockTraceClass
end Inflation.Bosonic

import Inflation.Bosonic.ReferenceBlocks
import Inflation.Bosonic.CanonicalPartialTranspose

/-! General local-channel PT transport on its actual trace-class graph.
Complex polarization and density of finite matrix units prove block naturality.
There is no globally trace-norm-continuous partial transpose assumption. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace
open scoped ComplexOrder ENNReal
open FockTraceClass
namespace FockChannel

/-- Pure reference compatibility extends to off-diagonal reference factors. -/
theorem tensor_cross_product {ι μ κ : Type} (C : FockChannel ι μ)
    (y z : FockSpace κ) (T : FockTraceClass ι) :
    C.tensor κ (rightCrossProduct y z T) = rightCrossProduct y z (C.map T) := by
  simp only [right_cross_product_polarization,map_smul,map_add,map_sub,C.tensor_product]

/-- Extracting a reference block commutes with the same local channel,
for every trace-class input. -/
theorem tensor_reference_block_map {ι μ κ : Type} (C : FockChannel ι μ) (r s : κ) :
    (referenceBlock r s).comp (C.tensor κ) = C.map.comp (referenceBlock r s) := by
  apply trace_map_ext_matrix_units
  rintro ⟨i,k⟩ ⟨j,l⟩
  have he : rankOneOp (ket (i,k)) (ket (j,l)) =
      rightCrossProduct (ket k) (ket l) (rankOneOp (ket i) (ket j)) := by
    simp only [right_cross_product_rankOne,fock_product_kets]
  simp only [ContinuousLinearMap.comp_apply]
  rw [he,tensor_cross_product,reference_block_cross_product,reference_block_cross_product,map_smul]

@[simp] theorem tensor_reference_block {ι μ κ : Type} (C : FockChannel ι μ)
    (r s : κ) (T : FockTraceClass (ι × κ)) :
    referenceBlock r s (C.tensor κ T) = C.map (referenceBlock r s T) :=
  congrArg (fun F : FockTraceClass (ι × κ) →L[ℂ] FockTraceClass μ => F T)
    (tensor_reference_block_map C r s)

/-- General local-channel transport of an existing TRACE-CLASS PT.
Both original operators stay in the original domain under C.tensor. -/
theorem tensor_partial_transpose {ι μ κ : Type} (C : FockChannel ι μ)
    (T S : FockTraceClass (ι × κ)) (hPT : HasReferencePartialTranspose T.val S.val) :
    HasReferencePartialTranspose (C.tensor κ T).val (C.tensor κ S).val := by
  intro a b r s
  calc
    _ = inner ℂ (ket a) ((referenceBlock r s (C.tensor κ S)).val (ket b)) :=
      (reference_block_coefficient r s (C.tensor κ S) a b).symm
    _ = inner ℂ (ket a) ((C.map (referenceBlock r s S)).val (ket b)) := by
      rw [tensor_reference_block]
    _ = inner ℂ (ket a) ((C.map (referenceBlock s r T)).val (ket b)) := by
      rw [reference_block_pt T S hPT r s]
    _ = inner ℂ (ket a) ((referenceBlock s r (C.tensor κ T)).val (ket b)) := by
      rw [tensor_reference_block]
    _ = _ := reference_block_coefficient s r (C.tensor κ T) a b

/-- The transported trace-class operator is the canonical bounded PT of
this same output, not just a separately declared candidate. -/
theorem tensor_canonical_pt_of_trace_class_pair {ι μ κ : Type} (C : FockChannel ι μ)
    (T S : FockTraceClass (ι × κ)) (hPT : HasReferencePartialTranspose T.val S.val) :
    canonicalReferencePT (C.tensor κ T) = (C.tensor κ S).val :=
  canonical_reference_pt_unique _ _ (tensor_partial_transpose C T S hPT)

end FockChannel
end Inflation.Bosonic

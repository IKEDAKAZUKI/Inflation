import Inflation.Bosonic.HSPartialTranspose
import Inflation.Bosonic.SeparablePPT

/-! The canonical reference PT exists for every trace-class input as an
actual bounded Hilbert--Schmidt operator. Its codomain is NOT trace class.
Closed separability supplies positivity without an externally provided PT. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace
open scoped ComplexOrder ENNReal

lemma hs_partial_transpose_add {ι κ : Type*} (A B : FockOperator (ι × κ))
    (hA : IsFockHilbertSchmidt A) (hB : IsFockHilbertSchmidt B) :
    hsPartialTranspose (A+B) (hs_add A B hA hB).1 =
      hsPartialTranspose A hA + hsPartialTranspose B hB := by
  apply reference_partial_transpose_unique (hs_partial_transpose_correct _ (hs_add A B hA hB).1)
  intro i j k l
  simp only [ContinuousLinearMap.add_apply,inner_add_right,
    hs_partial_transpose_correct A hA i j k l,hs_partial_transpose_correct B hB i j k l]

lemma hs_partial_transpose_smul {ι κ : Type*} (z : ℂ) (A : FockOperator (ι × κ))
    (hA : IsFockHilbertSchmidt A) :
    hsPartialTranspose (z • A) (hs_smul z A hA) = z • hsPartialTranspose A hA := by
  apply reference_partial_transpose_unique (hs_partial_transpose_correct _ (hs_smul z A hA))
  intro i j k l
  simp only [ContinuousLinearMap.smul_apply,inner_smul_right,
    hs_partial_transpose_correct A hA i j k l]

/-- Canonical PT on the original trace-class subtype, into bounded operators. -/
def canonicalReferencePT {ι κ : Type*} (T : FockTraceClass (ι × κ)) : FockOperator (ι × κ) :=
  hsPartialTranspose T.val (trace_class_is_hs T.val T.property).1

theorem canonical_reference_pt_correct {ι κ : Type*} (T : FockTraceClass (ι × κ)) :
    HasReferencePartialTranspose T.val (canonicalReferencePT T) :=
  hs_partial_transpose_correct T.val (trace_class_is_hs T.val T.property).1

theorem canonical_reference_pt_hs {ι κ : Type*} (T : FockTraceClass (ι × κ)) :
    IsFockHilbertSchmidt (canonicalReferencePT T) ∧
    fockHSNorm (canonicalReferencePT T) = fockHSNorm T.val :=
  hs_partial_transpose_isometry T.val (trace_class_is_hs T.val T.property).1

/-- The full norm chain is derived on the correct domains. -/
theorem canonical_reference_pt_norm_bounds {ι κ : Type*} (T : FockTraceClass (ι × κ)) :
    ‖canonicalReferencePT T‖ ≤ fockHSNorm (canonicalReferencePT T) ∧
    fockHSNorm (canonicalReferencePT T) = fockHSNorm T.val ∧
    fockHSNorm T.val ≤ ‖T‖ :=
  ⟨hs_operator_norm_le _ (canonical_reference_pt_hs T).1,
    (canonical_reference_pt_hs T).2,(trace_class_is_hs T.val T.property).2⟩

/-- Norm-one control from S1 to B(H), via the proved S2 isometry. -/
def referencePTToOperator {ι κ : Type*} :
    FockTraceClass (ι × κ) →L[ℂ] FockOperator (ι × κ) :=
  ({toFun := canonicalReferencePT,
    map_add' := by
      intro A B
      exact hs_partial_transpose_add A.val B.val
        (trace_class_is_hs A.val A.property).1 (trace_class_is_hs B.val B.property).1,
    map_smul' := by
      intro z A
      exact hs_partial_transpose_smul z A.val (trace_class_is_hs A.val A.property).1} :
    FockTraceClass (ι × κ) →ₗ[ℂ] FockOperator (ι × κ)).mkContinuous 1 (by
      intro T
      change ‖canonicalReferencePT T‖ ≤ 1*‖T‖
      rw [one_mul]
      have h := canonical_reference_pt_norm_bounds T
      exact (h.1.trans_eq h.2.1).trans h.2.2)

@[simp] theorem reference_pt_to_operator_apply {ι κ : Type*} (T : FockTraceClass (ι × κ)) :
    referencePTToOperator T = canonicalReferencePT T := rfl

/-- Every supplied bounded PT is this same constructed operator. -/
theorem canonical_reference_pt_unique {ι κ : Type*} (T : FockTraceClass (ι × κ))
    (S : FockOperator (ι × κ)) (h : HasReferencePartialTranspose T.val S) :
    canonicalReferencePT T = S := reference_partial_transpose_unique (canonical_reference_pt_correct T) h

theorem canonical_reference_pt_selfadjoint {ι κ : Type*} (T : FockTraceClass (ι × κ))
    (hT : IsSelfAdjoint T.val) : IsSelfAdjoint (canonicalReferencePT T) :=
  reference_pt_selfadjoint (canonical_reference_pt_correct T) hT

/-- The diagonal trace is preserved; this does not assert trace-class
membership of the output absolute value. -/
theorem canonical_reference_pt_trace {ι κ : Type*} (T : FockTraceClass (ι × κ)) :
    fockTrace (canonicalReferencePT T) = FockTraceClass.trace T :=
  reference_pt_trace (canonical_reference_pt_correct T)

/-- Full trace-norm closed separability implies positivity of the canonical
bounded PT. No countable product decomposition or external PT is required. -/
theorem separable_canonical_reference_pt_nonneg {ι κ : Type*} (T : FockTraceClass (ι × κ))
    (hT : FockTraceClass.IsSeparable T) : 0 ≤ canonicalReferencePT T :=
  FockTraceClass.separable_partial_transpose_nonneg hT (canonical_reference_pt_correct T)

/-- Trace-norm changes of the input control the operator-norm change of PT. -/
theorem canonical_reference_pt_lipschitz {ι κ : Type*} (T S : FockTraceClass (ι × κ)) :
    ‖canonicalReferencePT T - canonicalReferencePT S‖ ≤ ‖T-S‖ := by
  have he : canonicalReferencePT T - canonicalReferencePT S = canonicalReferencePT (T-S) :=
    ((referencePTToOperator (ι:=ι) (κ:=κ)).map_sub T S).symm
  rw [he]
  have h := canonical_reference_pt_norm_bounds (T-S)
  exact (h.1.trans_eq h.2.1).trans h.2.2

end Inflation.Bosonic

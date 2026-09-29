import Mukanov.Bosonic.TensorObservables
import Mukanov.Bosonic.LocalChannels

/-! Actual all-reference channels from Hilbert isometries and partial trace.
This supplies the operator-level dilation machinery. It does not assert the
existence of an implementing Gaussian unitary for an arbitrary symplectic matrix. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Mukanov.Bosonic
open Filter Topology InnerProductSpace
open scoped ComplexOrder ENNReal
open FockTraceClass

/-- Rectangular amplification on the original coefficient Hilbert spaces. -/
def fockAmplifyMap {ι μ κ : Type*} (A : FockSpace ι →L[ℂ] FockSpace μ) :
    FockSpace (ι × κ) →L[ℂ] FockSpace (μ × κ) :=
  ((fockSliceIsometry (ι:=μ) (κ:=κ)).toContinuousLinearMap.adjoint.comp
    (lp.mapCLM 2 (fun _ : κ => A) (norm_nonneg A) (fun _ => le_rfl))).comp
    (fockSliceIsometry (ι:=ι) (κ:=κ)).toContinuousLinearMap

@[simp] lemma fock_amplify_map_apply {ι μ κ : Type*}
    (A : FockSpace ι →L[ℂ] FockSpace μ) (x : FockSpace (ι × κ)) (i : μ) (r : κ) :
    fockAmplifyMap A x (i,r) = A (fockSlice r x) i := by
  change fockSliceIsometry.toContinuousLinearMap.adjoint
    (lp.mapCLM 2 (fun _ : κ => A) (norm_nonneg A) (fun _ => le_rfl)
      (fockSliceIsometry x)) (i,r) = _
  rw [slice_isometry_adjoint_coefficient]
  rfl

@[simp] lemma fock_slice_amplify_map {ι μ κ : Type*}
    (A : FockSpace ι →L[ℂ] FockSpace μ) (x : FockSpace (ι × κ)) (r : κ) :
    fockSlice r (fockAmplifyMap A x) = A (fockSlice r x) := by
  apply lp.ext
  funext i
  exact fock_amplify_map_apply A x i r

@[simp] lemma fock_amplify_map_product {ι μ κ : Type*}
    (A : FockSpace ι →L[ℂ] FockSpace μ) (x : FockSpace ι) (y : FockSpace κ) :
    fockAmplifyMap A (fockProduct x y) = fockProduct (A x) y := by
  apply lp.ext
  funext p
  rcases p with ⟨i,r⟩
  simp only [fock_amplify_map_apply, fock_slice_product, map_smul,
    lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, fock_product_apply, mul_comm]

lemma fock_amplify_isometry_norm {ι μ κ : Type*}
    (V : FockSpace ι →ₗᵢ[ℂ] FockSpace μ) (x : FockSpace (ι × κ)) :
    ‖fockAmplifyMap V.toContinuousLinearMap x‖ = ‖x‖ := by
  have hl := fock_slice_square_sum (fockAmplifyMap V.toContinuousLinearMap x)
  have hr := fock_slice_square_sum x
  simp only [fock_slice_amplify_map, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometry.norm_map] at hl
  have he := hl.unique hr
  nlinarith [norm_nonneg x, norm_nonneg (fockAmplifyMap V.toContinuousLinearMap x)]

def fockAmplifyIsometry {ι μ κ : Type*} (V : FockSpace ι →ₗᵢ[ℂ] FockSpace μ) :
    FockSpace (ι × κ) →ₗᵢ[ℂ] FockSpace (μ × κ) where
  toLinearMap := (fockAmplifyMap V.toContinuousLinearMap).toLinearMap
  norm_map' := fock_amplify_isometry_norm V

@[simp] lemma fock_amplify_isometry_product {ι μ κ : Type*}
    (V : FockSpace ι →ₗᵢ[ℂ] FockSpace μ) (x : FockSpace ι) (y : FockSpace κ) :
    fockAmplifyIsometry V (fockProduct x y) = fockProduct (V x) y :=
  fock_amplify_map_product V.toContinuousLinearMap x y

lemma isometry_push_product {ι μ κ : Type*} (V : FockSpace ι →ₗᵢ[ℂ] FockSpace μ)
    (y : FockSpace κ) (T : FockTraceClass ι) :
    isometryPush (fockAmplifyIsometry V) (rightProduct y T) =
      rightProduct y (isometryPush V T) := by
  have he : (isometryPush (fockAmplifyIsometry V)).comp (rightProduct y) =
      (rightProduct y).comp (isometryPush V) := by
    apply trace_map_ext_matrix_units
    intro i j
    simp only [ContinuousLinearMap.comp_apply, right_product_rankOne,
      isometryPush_rankOne, fock_amplify_isometry_product]
  exact congrArg (fun L : FockTraceClass ι →L[ℂ] FockTraceClass (μ × κ) => L T) he

/-- Constructed all-reference channel, including off-diagonal and nonpositive inputs. -/
def isometryFockChannel {ι μ : Type} (V : FockSpace ι →ₗᵢ[ℂ] FockSpace μ) :
    FockChannel ι μ where
  map := isometryPush V
  positive := fun T hT => sandwich_nonneg _ T hT
  trace_preserving := isometryPush_trace V
  tensor := fun κ => isometryPush (fockAmplifyIsometry (κ:=κ) V)
  tensor_positive := fun κ T hT => sandwich_nonneg _ T hT
  tensor_trace := fun κ => isometryPush_trace (fockAmplifyIsometry (κ:=κ) V)
  tensor_product := fun κ => isometry_push_product V

/-- Exchange the environment and reference while keeping the system fixed. -/
def exchangeEnvironmentReference (ι ε κ : Type*) : ((ι × ε) × κ) ≃ ((ι × κ) × ε) where
  toFun := fun p => ((p.1.1,p.2),p.1.2)
  invFun := fun p => ((p.1.1,p.2),p.1.2)
  left_inv := by rintro ⟨⟨i,e⟩,r⟩; rfl
  right_inv := by rintro ⟨⟨i,r⟩,e⟩; rfl

@[simp] lemma exchange_environment_reference_product {ι ε κ : Type*}
    (x : FockSpace ι) (y : FockSpace ε) (z : FockSpace κ) :
    fockReindex (exchangeEnvironmentReference ι ε κ)
      (fockProduct (fockProduct x y) z) = fockProduct (fockProduct x z) y := by
  apply lp.ext
  funext p
  rcases p with ⟨⟨i,r⟩,e⟩
  simp only [fock_reindex_apply, exchangeEnvironmentReference, Equiv.coe_fn_mk,
    Equiv.symm_mk, fock_product_apply]
  ring

namespace FockTraceClass

def referencePartialTrace {ι ε κ : Type*} :
    FockTraceClass ((ι × ε) × κ) →L[ℂ] FockTraceClass (ι × κ) :=
  partialTrace.comp (isometryPush (fockReindex (exchangeEnvironmentReference ι ε κ)).toLinearIsometry)

lemma reference_partial_trace_product {ι ε κ : Type*}
    (y : FockSpace κ) (T : FockTraceClass (ι × ε)) :
    referencePartialTrace (rightProduct y T) = rightProduct y (partialTrace T) := by
  have he : referencePartialTrace.comp (rightProduct y) =
      (rightProduct y).comp (partialTrace (ι:=ι) (κ:=ε)) := by
    apply trace_map_ext_matrix_units
    rintro ⟨i,e⟩ ⟨j,f⟩
    rw [← fock_product_kets i e, ← fock_product_kets j f]
    simp only [ContinuousLinearMap.comp_apply, right_product_rankOne,
      referencePartialTrace, isometryPush_rankOne,
      LinearIsometryEquiv.coe_toLinearIsometry, exchange_environment_reference_product,
      partial_trace_product_dyad, map_smul]
  exact congrArg (fun L : FockTraceClass (ι × ε) →L[ℂ] FockTraceClass (ι × κ) => L T) he

end FockTraceClass

/-- A genuine local reduction with every external reference retained. -/
def partialTraceFockChannel (ι ε : Type) : FockChannel (ι × ε) ι where
  map := partialTrace
  positive := partial_trace_nonneg
  trace_preserving := partial_trace_trace
  tensor := fun κ => referencePartialTrace
  tensor_positive := by
    intro κ T hT
    exact partial_trace_nonneg _ (sandwich_nonneg _ T hT)
  tensor_trace := by
    intro κ T
    simp only [referencePartialTrace, ContinuousLinearMap.comp_apply,
      partial_trace_trace, isometryPush_trace]
  tensor_product := fun κ => reference_partial_trace_product

end Mukanov.Bosonic

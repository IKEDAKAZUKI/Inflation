import Inflation.Bosonic.IsometryChannels
import Inflation.Bosonic.CharacteristicUniqueness

/-! Preparation of an arbitrary actual mixed environment. The positive CFC
square-root columns give an operator-norm absolutely convergent series of
trace-class maps, including every reference extension. No Gaussianity,
covariance, or separability claim is assumed as a field. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace
open scoped ComplexOrder ENNReal
open FockTraceClass

namespace FockTraceClass

lemma isometry_push_norm_le {ι μ : Type*} (V : FockSpace ι →ₗᵢ[ℂ] FockSpace μ)
    (T : FockTraceClass ι) : ‖isometryPush V T‖ ≤ ‖T‖ := by
  have hb := sandwich_norm_le V.toContinuousLinearMap V.toContinuousLinearMap.adjoint T
  rw [ContinuousLinearMap.adjoint.norm_map] at hb
  have hv := V.norm_toContinuousLinearMap_le
  calc
    _ ≤ ‖V.toContinuousLinearMap‖ * ‖T‖ * ‖V.toContinuousLinearMap‖ := hb
    _ ≤ 1 * ‖T‖ * 1 := mul_le_mul
      (mul_le_mul_of_nonneg_right hv (norm_nonneg T)) hv
      (norm_nonneg _) (by positivity)
    _ = _ := by ring

lemma right_product_map_norm_le {ι ε : Type*} (y : FockSpace ε) :
    ‖rightProduct (ι:=ι) y‖ ≤ ‖y‖^2 := by
  have he : ‖fockRightEmbed (ι:=ι) y‖ ≤ ‖y‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg y)
    intro x
    simp [mul_comm]
  apply ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg _)
  intro T
  have hb := sandwich_norm_le (fockRightEmbed y) (fockRightEmbed y).adjoint T
  rw [ContinuousLinearMap.adjoint.norm_map] at hb
  calc
    _ ≤ ‖fockRightEmbed y‖ * ‖T‖ * ‖fockRightEmbed y‖ := hb
    _ ≤ ‖y‖ * ‖T‖ * ‖y‖ := mul_le_mul
      (mul_le_mul_of_nonneg_right he (norm_nonneg T)) he
      (norm_nonneg _) (by positivity)
    _ = _ := by ring

lemma right_product_trace_all {ι ε : Type*} (y : FockSpace ε) (T : FockTraceClass ι) :
    trace (rightProduct y T) = (‖y‖^2 : ℝ) * trace T := by
  have he : trace.comp (rightProduct y) = ((‖y‖^2 : ℝ) : ℂ) • (trace (ι:=ι)) := by
    apply trace_map_ext_matrix_units
    intro i j
    simp only [ContinuousLinearMap.comp_apply, right_product_rankOne, rankOneOp_trace,
      ContinuousLinearMap.smul_apply, fock_product_inner, fock_inner_self, smul_eq_mul]
    ring
  exact congrArg (fun L : FockTraceClass ι →L[ℂ] ℂ => L T) he

/-- Insert the environment between the system and an unchanged reference. -/
def referenceInsertion {ι ε κ : Type*} (y : FockSpace ε) :
    FockTraceClass (ι × κ) →L[ℂ] FockTraceClass ((ι × ε) × κ) :=
  (isometryPush (fockReindex (exchangeEnvironmentReference ι κ ε)).toLinearIsometry).comp
    (rightProduct y)

lemma reference_insertion_norm_le {ι ε κ : Type*} (y : FockSpace ε) :
    ‖referenceInsertion (ι:=ι) (κ:=κ) y‖ ≤ ‖y‖^2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg _)
  intro T
  exact (isometry_push_norm_le _ _).trans
    (((rightProduct (ι:=ι × κ) y).le_opNorm T).trans
      (mul_le_mul_of_nonneg_right (right_product_map_norm_le y) (norm_nonneg T)))

lemma reference_insertion_trace {ι ε κ : Type*} (y : FockSpace ε)
    (T : FockTraceClass (ι × κ)) :
    trace (referenceInsertion y T) = (‖y‖^2 : ℝ) * trace T := by
  rw [referenceInsertion, ContinuousLinearMap.comp_apply, isometryPush_trace,
    right_product_trace_all]

lemma reference_insertion_positive {ι ε κ : Type*} (y : FockSpace ε)
    (T : FockTraceClass (ι × κ)) (hT : 0 ≤ T.val) :
    0 ≤ (referenceInsertion y T).val :=
  sandwich_nonneg _ _ (sandwich_nonneg _ T hT)

lemma reference_insertion_product {ι ε κ : Type*} (y : FockSpace ε)
    (z : FockSpace κ) (T : FockTraceClass ι) :
    referenceInsertion y (rightProduct z T) = rightProduct z (rightProduct y T) := by
  have he : (referenceInsertion y).comp (rightProduct z) =
      (rightProduct z).comp (rightProduct (ι:=ι) y) := by
    apply trace_map_ext_matrix_units
    intro i j
    simp only [referenceInsertion, ContinuousLinearMap.comp_apply, right_product_rankOne,
      isometryPush_rankOne, LinearIsometryEquiv.coe_toLinearIsometry,
      exchange_environment_reference_product]
  exact congrArg (fun L : FockTraceClass ι →L[ℂ] FockTraceClass ((ι × ε) × κ) => L T) he

/-- Columns of the SAME environment state, without replacing it by a vacuum. -/
def environmentColumn {ε : Type*} (σ : FockTraceClass ε) (i : ε) : FockSpace ε :=
  CFC.sqrt σ.val (ket i)

lemma environment_column_weights {ε : Type*} (σ : FockTraceClass ε) (hσ : IsDensity σ) :
    HasSum (fun i => ‖environmentColumn σ i‖^2) 1 := density_square_root_weights σ hσ

lemma density_insertion_summable {ι ε : Type*} (σ : FockTraceClass ε) (hσ : IsDensity σ) :
    Summable (fun i => rightProduct (ι:=ι) (environmentColumn σ i)) :=
  (environment_column_weights σ hσ).summable.of_norm_bounded (fun i => right_product_map_norm_le _)

lemma density_reference_insertion_summable {ι ε κ : Type*}
    (σ : FockTraceClass ε) (hσ : IsDensity σ) :
    Summable (fun i => referenceInsertion (ι:=ι) (κ:=κ) (environmentColumn σ i)) :=
  (environment_column_weights σ hσ).summable.of_norm_bounded (fun i => reference_insertion_norm_le _)

def densityInsertion {ι ε : Type*} (σ : FockTraceClass ε) :
    FockTraceClass ι →L[ℂ] FockTraceClass (ι × ε) :=
  ∑' i, rightProduct (environmentColumn σ i)

def densityReferenceInsertion {ι ε κ : Type*} (σ : FockTraceClass ε) :
    FockTraceClass (ι × κ) →L[ℂ] FockTraceClass ((ι × ε) × κ) :=
  ∑' i, referenceInsertion (environmentColumn σ i)

lemma density_insertion_hasSum {ι ε : Type*} (σ : FockTraceClass ε) (hσ : IsDensity σ)
    (T : FockTraceClass ι) :
    HasSum (fun i => rightProduct (environmentColumn σ i) T) (densityInsertion σ T) := by
  have hs := (ContinuousLinearMap.apply ℂ (FockTraceClass (ι × ε)) T).hasSum
    (density_insertion_summable (ι:=ι) σ hσ).hasSum
  simpa only [ContinuousLinearMap.apply_apply, densityInsertion] using hs

lemma density_reference_insertion_hasSum {ι ε κ : Type*}
    (σ : FockTraceClass ε) (hσ : IsDensity σ) (T : FockTraceClass (ι × κ)) :
    HasSum (fun i => referenceInsertion (environmentColumn σ i) T) (densityReferenceInsertion σ T) := by
  have hs := (ContinuousLinearMap.apply ℂ (FockTraceClass ((ι × ε) × κ)) T).hasSum
    (density_reference_insertion_summable (ι:=ι) (κ:=κ) σ hσ).hasSum
  simpa only [ContinuousLinearMap.apply_apply, densityReferenceInsertion] using hs

lemma density_insertion_positive {ι ε : Type*} (σ : FockTraceClass ε) (hσ : IsDensity σ)
    (T : FockTraceClass ι) (hT : 0 ≤ T.val) : 0 ≤ (densityInsertion σ T).val := by
  have hs := toOperator.hasSum (density_insertion_hasSum σ hσ T)
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds hs
    (fun s => Finset.sum_nonneg (fun i hi => sandwich_nonneg _ T hT))

lemma density_reference_insertion_positive {ι ε κ : Type*}
    (σ : FockTraceClass ε) (hσ : IsDensity σ) (T : FockTraceClass (ι × κ))
    (hT : 0 ≤ T.val) : 0 ≤ (densityReferenceInsertion σ T).val := by
  have hs := toOperator.hasSum (density_reference_insertion_hasSum σ hσ T)
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds hs
    (fun s => Finset.sum_nonneg (fun i hi => reference_insertion_positive _ T hT))

lemma density_insertion_trace {ι ε : Type*} (σ : FockTraceClass ε) (hσ : IsDensity σ)
    (T : FockTraceClass ι) : trace (densityInsertion σ T) = trace T := by
  have hl := trace.hasSum (density_insertion_hasSum σ hσ T)
  have hr := (Complex.ofRealCLM.hasSum (environment_column_weights σ hσ)).mul_right (trace T)
  simp only [right_product_trace_all] at hl
  simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using hl.unique hr

lemma density_reference_insertion_trace {ι ε κ : Type*}
    (σ : FockTraceClass ε) (hσ : IsDensity σ) (T : FockTraceClass (ι × κ)) :
    trace (densityReferenceInsertion σ T) = trace T := by
  have hl := trace.hasSum (density_reference_insertion_hasSum σ hσ T)
  have hr := (Complex.ofRealCLM.hasSum (environment_column_weights σ hσ)).mul_right (trace T)
  simp only [reference_insertion_trace] at hl
  simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using hl.unique hr

lemma density_reference_insertion_product {ι ε κ : Type*}
    (σ : FockTraceClass ε) (hσ : IsDensity σ) (y : FockSpace κ) (T : FockTraceClass ι) :
    densityReferenceInsertion σ (rightProduct y T) = rightProduct y (densityInsertion σ T) := by
  have hl := density_reference_insertion_hasSum σ hσ (rightProduct y T)
  have hr := (rightProduct y).hasSum (density_insertion_hasSum σ hσ T)
  simp only [reference_insertion_product] at hl
  exact hl.unique hr

/-- Pairing identifies the prepared factor as the ORIGINAL mixed density. -/
theorem density_insertion_tensor_pairing {ι ε : Type*}
    (σ : FockTraceClass ε) (hσ : IsDensity σ) (A : FockOperator ι) (B : FockOperator ε)
    (T : FockTraceClass ι) :
    boundedPairing (fockTensorOperator A B) (densityInsertion σ T) =
      boundedPairing A T * boundedPairing B σ := by
  have hl := (boundedPairing (fockTensorOperator A B)).hasSum (density_insertion_hasSum σ hσ T)
  have hr := ((boundedPairing B).hasSum (positive_rank_one_hasSum σ hσ.1)).mul_left (boundedPairing A T)
  apply hl.unique
  apply hr.congr_fun
  intro i
  rw [trace_pairing_rank_one_image]
  have hx : rightProduct (environmentColumn σ i) T =
      rightCrossProduct (environmentColumn σ i) (environmentColumn σ i) T := rfl
  rw [hx, tensor_pairing_cross_product]
  simp only [environmentColumn]
  ring

end FockTraceClass

/-- Input-independent mixed-state preparation with every actual reference extension. -/
def prepareEnvironmentFockChannel (ι ε : Type) (σ : FockTraceClass ε) (hσ : IsDensity σ) :
    FockChannel ι (ι × ε) where
  map := densityInsertion σ
  positive := density_insertion_positive σ hσ
  trace_preserving := density_insertion_trace σ hσ
  tensor := fun κ => densityReferenceInsertion σ
  tensor_positive := fun κ => density_reference_insertion_positive σ hσ
  tensor_trace := fun κ => density_reference_insertion_trace σ hσ
  tensor_product := fun κ => density_reference_insertion_product σ hσ

end Inflation.Bosonic

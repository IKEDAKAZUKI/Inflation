import Inflation.Bosonic.ColumnPurification

/-! Explicit Kraus columns of the existing dilation with its external reference
retained. The environment and reference have distinct coordinate positions. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace
open scoped ComplexOrder ENNReal
open FockTraceClass

/-- Insert E between S and R, in the order used by referenceInsertion. -/
def insertEnvironmentVector {ι ε κ : Type} (x : FockSpace (ι × κ))
    (q : FockSpace ε) : FockSpace ((ι × ε) × κ) :=
  fockReindex (exchangeEnvironmentReference ι κ ε) (fockProduct x q)

/-- E remains the last factor after the actual U on S,E and identity on R. -/
def preparedJointVector {ι ε κ : Type}
    (U : FockSpace (ι × ε) ≃ₗᵢ[ℂ] FockSpace (ι × ε))
    (x : FockSpace (ι × κ)) (q : FockSpace ε) : FockSpace ((ι × κ) × ε) :=
  fockReindex (exchangeEnvironmentReference ι ε κ)
    (fockAmplifyIsometry U.toLinearIsometry (insertEnvironmentVector x q))

@[simp] theorem prepared_joint_vector_norm {ι ε κ : Type}
    (U : FockSpace (ι × ε) ≃ₗᵢ[ℂ] FockSpace (ι × ε))
    (x : FockSpace (ι × κ)) (q : FockSpace ε) :
    ‖preparedJointVector U x q‖ = ‖x‖ * ‖q‖ := by
  simp only [preparedJointVector, insertEnvironmentVector,
    LinearIsometryEquiv.norm_map, LinearIsometry.norm_map, fock_product_norm]

@[simp] theorem prepared_joint_vector_inner {ι ε κ : Type}
    (U : FockSpace (ι × ε) ≃ₗᵢ[ℂ] FockSpace (ι × ε))
    (x y : FockSpace (ι × κ)) (q r : FockSpace ε) :
    inner ℂ (preparedJointVector U x q) (preparedJointVector U y r) =
      inner ℂ x y * inner ℂ q r := by
  simp only [preparedJointVector, insertEnvironmentVector,
    LinearIsometryEquiv.inner_map_map, LinearIsometry.inner_map_map, fock_product_inner]

/-- Double Parseval supplies the actual square-summable reduced columns. -/
theorem sliced_family_square_summable {ι ε α : Type}
    (v : α → FockSpace (ι × ε)) (hv : Summable (fun a => ‖v a‖^2)) :
    Summable (fun p : α × ε => ‖fockSlice p.2 (v p.1)‖^2) := by
  apply (summable_prod_of_nonneg (fun p => sq_nonneg ‖fockSlice p.2 (v p.1)‖)).mpr
  refine ⟨fun a => (fock_slice_square_sum (v a)).summable, ?_⟩
  simpa only [(fock_slice_square_sum _).tsum_eq] using hv

/-- The column sum is the existing reference-extended map, in trace norm. -/
theorem prepared_dilation_pure_joint_series {ι ε κ : Type}
    (U : FockSpace (ι × ε) ≃ₗᵢ[ℂ] FockSpace (ι × ε))
    (sigma : FockTraceClass ε) (hsigma : IsDensity sigma) (x : FockSpace (ι × κ)) :
    HasSum (fun a => partialTrace (rankOneOp
      (preparedJointVector U x (environmentColumn sigma a))
      (preparedJointVector U x (environmentColumn sigma a))))
      ((preparedDilation U sigma hsigma).tensor κ (rankOneOp x x)) := by
  let F : FockTraceClass ((ι × ε) × κ) →L[ℂ] FockTraceClass (ι × κ) :=
    referencePartialTrace.comp (isometryPush (fockAmplifyIsometry U.toLinearIsometry))
  have h := F.hasSum (density_reference_insertion_hasSum sigma hsigma (rankOneOp x x))
  simpa only [F, ContinuousLinearMap.comp_apply, referenceInsertion, right_product_rankOne,
    isometryPush_rankOne, referencePartialTrace, LinearIsometryEquiv.coe_toLinearIsometry,
    preparedJointVector, insertEnvironmentVector, preparedDilation, FockChannel.comp,
    partialTraceFockChannel, isometryFockChannel, prepareEnvironmentFockChannel] using h

/-- The original environmental CFC columns are retained in the construction. -/
def preparedKrausColumn {ι ε κ : Type}
    (U : FockSpace (ι × ε) ≃ₗᵢ[ℂ] FockSpace (ι × ε))
    (sigma : FockTraceClass ε) (x : FockSpace (ι × κ)) (p : ε × ε) :
    FockSpace (ι × κ) :=
  fockSlice p.2 (preparedJointVector U x (environmentColumn sigma p.1))

theorem prepared_kraus_column_square_summable {ι ε κ : Type}
    (U : FockSpace (ι × ε) ≃ₗᵢ[ℂ] FockSpace (ι × ε))
    (sigma : FockTraceClass ε) (hsigma : IsDensity sigma) (x : FockSpace (ι × κ)) :
    Summable (fun p => ‖preparedKrausColumn U sigma x p‖^2) := by
  change Summable (fun p : ε × ε =>
    ‖fockSlice p.2 (preparedJointVector U x (environmentColumn sigma p.1))‖^2)
  apply sliced_family_square_summable (fun a => preparedJointVector U x (environmentColumn sigma a))
  simpa only [prepared_joint_vector_norm, mul_pow] using
    (environment_column_weights sigma hsigma).summable.mul_left (‖x‖^2)

/-- No output definition is replaced. Both indices sum to the original map. -/
theorem prepared_kraus_column_hasSum {ι ε κ : Type}
    (U : FockSpace (ι × ε) ≃ₗᵢ[ℂ] FockSpace (ι × ε))
    (sigma : FockTraceClass ε) (hsigma : IsDensity sigma) (x : FockSpace (ι × κ)) :
    HasSum (fun p => rankOneOp (preparedKrausColumn U sigma x p)
      (preparedKrausColumn U sigma x p))
      ((preparedDilation U sigma hsigma).tensor κ (rankOneOp x x)) := by
  have hn := prepared_kraus_column_square_summable U sigma hsigma x
  have hs : Summable (fun p => rankOneOp (preparedKrausColumn U sigma x p)
      (preparedKrausColumn U sigma x p)) := by
    apply Summable.of_norm
    simpa only [rankOneOp_norm, pow_two] using hn
  have hp := hs.hasSum.prod_fiberwise (fun a => partial_trace_rankOne
    (preparedJointVector U x (environmentColumn sigma a))
    (preparedJointVector U x (environmentColumn sigma a)))
  have he := hp.unique (prepared_dilation_pure_joint_series U sigma hsigma x)
  simpa only [he] using hs.hasSum

/-- A constructed rectangular factor for the existing all-reference output. -/
def preparedPurification {ι ε κ : Type}
    (U : FockSpace (ι × ε) ≃ₗᵢ[ℂ] FockSpace (ι × ε))
    (sigma : FockTraceClass ε) (hsigma : IsDensity sigma) (x : FockSpace (ι × κ)) :
    FockSpace (ε × ε) →L[ℂ] FockSpace (ι × κ) :=
  fockColumnOperator (preparedKrausColumn U sigma x)
    (prepared_kraus_column_square_summable U sigma hsigma x)

theorem prepared_purification_hs {ι ε κ : Type}
    (U : FockSpace (ι × ε) ≃ₗᵢ[ℂ] FockSpace (ι × ε))
    (sigma : FockTraceClass ε) (hsigma : IsDensity sigma) (x : FockSpace (ι × κ)) :
    IsFockHilbertSchmidt (preparedPurification U sigma hsigma x) :=
  fock_column_operator_hs _ _

theorem prepared_purification_factorization {ι ε κ : Type}
    (U : FockSpace (ι × ε) ≃ₗᵢ[ℂ] FockSpace (ι × ε))
    (sigma : FockTraceClass ε) (hsigma : IsDensity sigma) (x : FockSpace (ι × κ)) :
    ((preparedDilation U sigma hsigma).tensor κ (rankOneOp x x)).val =
      (preparedPurification U sigma hsigma x).comp
        (preparedPurification U sigma hsigma x).adjoint :=
  column_factorization_of_hasSum _ _ _ (prepared_kraus_column_hasSum U sigma hsigma x)

end Inflation.Bosonic

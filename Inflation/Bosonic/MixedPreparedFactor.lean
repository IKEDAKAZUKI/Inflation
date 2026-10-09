import Inflation.Bosonic.PreparedFamilyGram

/-! Mixed system-reference inputs add their original square-root column index.
The actual reference extension and environment are preserved. Every sum below
is square-summable or absolutely trace-norm summable before it is rearranged. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open InnerProductSpace FockTraceClass

lemma prepared_family_column_square_sum {ι ε κ α : Type}
    (U : FockSpace (ι × ε) ≃ₗᵢ[ℂ] FockSpace (ι × ε))
    (x : FockSpace (ι × κ)) (Q : FockSpace α →L[ℂ] FockSpace ε)
    (hQ : IsFockHilbertSchmidt Q) :
    HasSum (fun p : α × ε => ‖fockSlice p.2 (preparedJointVector U x (Q (ket p.1)))‖^2)
      (‖x‖^2*fockHSSquare Q) := by
  have hs := prepared_family_square_summable U x Q hQ
  have hf := hs.hasSum.prod_fiberwise (fun a => fock_slice_square_sum (preparedJointVector U x (Q (ket a))))
  have hr := hQ.hasSum.mul_left (‖x‖^2)
  simp only [prepared_joint_vector_norm,mul_pow] at hf
  have he := hf.unique hr
  simpa only [he,fockHSSquare] using hs.hasSum

lemma mixed_prepared_square_summable {ι ε κ α β : Type}
    (U : FockSpace (ι × ε) ≃ₗᵢ[ℂ] FockSpace (ι × ε))
    (A : FockSpace β →L[ℂ] FockSpace (ι × κ)) (hA : IsFockHilbertSchmidt A)
    (Q : FockSpace α →L[ℂ] FockSpace ε) (hQ : IsFockHilbertSchmidt Q) :
    Summable (fun p : β × (α × ε) =>
      ‖fockSlice p.2.2 (preparedJointVector U (A (ket p.1)) (Q (ket p.2.1)))‖^2) := by
  apply (summable_prod_of_nonneg (fun p => sq_nonneg _)).mpr
  refine ⟨fun j => (prepared_family_column_square_sum U (A (ket j)) Q hQ).summable,?_⟩
  simpa only [(prepared_family_column_square_sum U _ Q hQ).tsum_eq] using
    hA.mul_right (fockHSSquare Q)

def mixedPreparedFactor {ι ε κ α β : Type}
    (U : FockSpace (ι × ε) ≃ₗᵢ[ℂ] FockSpace (ι × ε))
    (A : FockSpace β →L[ℂ] FockSpace (ι × κ)) (hA : IsFockHilbertSchmidt A)
    (Q : FockSpace α →L[ℂ] FockSpace ε) (hQ : IsFockHilbertSchmidt Q) :
    FockSpace (β × (α × ε)) →L[ℂ] FockSpace (ι × κ) :=
  fockColumnOperator
    (fun p => fockSlice p.2.2 (preparedJointVector U (A (ket p.1)) (Q (ket p.2.1))))
    (mixed_prepared_square_summable U A hA Q hQ)

@[simp] lemma mixed_prepared_factor_column {ι ε κ α β : Type}
    (U : FockSpace (ι × ε) ≃ₗᵢ[ℂ] FockSpace (ι × ε))
    (A : FockSpace β →L[ℂ] FockSpace (ι × κ)) (hA : IsFockHilbertSchmidt A)
    (Q : FockSpace α →L[ℂ] FockSpace ε) (hQ : IsFockHilbertSchmidt Q) (p : β × (α × ε)) :
    mixedPreparedFactor U A hA Q hQ (ket p) =
      fockSlice p.2.2 (preparedJointVector U (A (ket p.1)) (Q (ket p.2.1))) :=
  fock_column_operator_ket _ _ p

lemma mixed_prepared_factor_hs {ι ε κ α β : Type}
    (U : FockSpace (ι × ε) ≃ₗᵢ[ℂ] FockSpace (ι × ε))
    (A : FockSpace β →L[ℂ] FockSpace (ι × κ)) (hA : IsFockHilbertSchmidt A)
    (Q : FockSpace α →L[ℂ] FockSpace ε) (hQ : IsFockHilbertSchmidt Q) :
    IsFockHilbertSchmidt (mixedPreparedFactor U A hA Q hQ) := fock_column_operator_hs _ _

/-- Full complex raw Gram, retaining the generally nonzero input/environment means. -/
theorem mixed_prepared_factor_gram {ι ε κ α β : Type}
    (U : FockSpace (ι × ε) ≃ₗᵢ[ℂ] FockSpace (ι × ε))
    (A B : FockSpace β →L[ℂ] FockSpace (ι × κ))
    (hA : IsFockHilbertSchmidt A) (hB : IsFockHilbertSchmidt B)
    (Q P : FockSpace α →L[ℂ] FockSpace ε)
    (hQ : IsFockHilbertSchmidt Q) (hP : IsFockHilbertSchmidt P) :
    fockHSInner (mixedPreparedFactor U A hA Q hQ) (mixedPreparedFactor U B hB P hP) =
      fockHSInner A B * fockHSInner Q P := by
  have hs := hs_inner_summable _ _ (mixed_prepared_factor_hs U A hA Q hQ)
    (mixed_prepared_factor_hs U B hB P hP)
  simp only [mixed_prepared_factor_column] at hs
  have hj (j : β) :
      HasSum (fun p : α × ε =>
        inner ℂ (fockSlice p.2 (preparedJointVector U (A (ket j)) (Q (ket p.1))))
          (fockSlice p.2 (preparedJointVector U (B (ket j)) (P (ket p.1)))))
        (inner ℂ (A (ket j)) (B (ket j))*fockHSInner Q P) := by
    have h := (hs_inner_summable _ _ (prepared_family_factor_hs U (A (ket j)) Q hQ)
      (prepared_family_factor_hs U (B (ket j)) P hP)).hasSum
    rw [← prepared_family_factor_gram U (A (ket j)) (B (ket j)) Q P hQ hP]
    simpa only [fockHSInner,prepared_family_factor_column] using h
  have hf := hs.hasSum.prod_fiberwise hj
  have hr := (hs_inner_summable A B hA hB).hasSum.mul_right (fockHSInner Q P)
  simpa only [fockHSInner,mixed_prepared_factor_column] using hf.unique hr

/-- The same original channel on arbitrary mixed joint density inputs. -/
theorem mixed_prepared_sqrt_series {ι ε κ : Type}
    (U : FockSpace (ι × ε) ≃ₗᵢ[ℂ] FockSpace (ι × ε))
    (rho : FockDensity (ι × κ)) (sigma : FockDensity ε) :
    HasSum (fun p : (ι × κ) × (ε × ε) =>
      rankOneOp
        (fockSlice p.2.2 (preparedJointVector U (CFC.sqrt rho.operator (ket p.1))
          (CFC.sqrt sigma.operator (ket p.2.1))))
        (fockSlice p.2.2 (preparedJointVector U (CFC.sqrt rho.operator (ket p.1))
          (CFC.sqrt sigma.operator (ket p.2.1)))))
      ((preparedDilation U (ofDensity sigma) ⟨sigma.positive,sigma.trace_one⟩).tensor κ (ofDensity rho)) := by
  have hn := mixed_prepared_square_summable U (CFC.sqrt rho.operator) (density_sqrt_hs rho)
    (CFC.sqrt sigma.operator) (density_sqrt_hs sigma)
  have hs : Summable (fun p : (ι × κ) × (ε × ε) =>
      rankOneOp (preparedKrausColumn U (ofDensity sigma) (CFC.sqrt rho.operator (ket p.1)) p.2)
        (preparedKrausColumn U (ofDensity sigma) (CFC.sqrt rho.operator (ket p.1)) p.2)) := by
    apply Summable.of_norm
    simpa only [rankOneOp_norm,pow_two,preparedKrausColumn,environmentColumn,ofDensity] using hn
  have hf := hs.hasSum.prod_fiberwise (fun j => prepared_kraus_column_hasSum U
    (ofDensity sigma) ⟨sigma.positive,sigma.trace_one⟩ (CFC.sqrt rho.operator (ket j)))
  have hr := ((preparedDilation U (ofDensity sigma) ⟨sigma.positive,sigma.trace_one⟩).tensor κ).hasSum
    (positive_rank_one_hasSum (ofDensity rho) rho.positive)
  have he := hf.unique hr
  have hfinal := hs.hasSum
  rw [he] at hfinal
  exact hfinal

/-- Factorization is derived for the original mixed output, with no supplied factor. -/
theorem mixed_prepared_sqrt_factorization {ι ε κ : Type}
    (U : FockSpace (ι × ε) ≃ₗᵢ[ℂ] FockSpace (ι × ε))
    (rho : FockDensity (ι × κ)) (sigma : FockDensity ε) :
    ((preparedDilation U (ofDensity sigma) ⟨sigma.positive,sigma.trace_one⟩).tensor κ (ofDensity rho)).val =
      (mixedPreparedFactor U (CFC.sqrt rho.operator) (density_sqrt_hs rho)
        (CFC.sqrt sigma.operator) (density_sqrt_hs sigma)).comp
      (mixedPreparedFactor U (CFC.sqrt rho.operator) (density_sqrt_hs rho)
        (CFC.sqrt sigma.operator) (density_sqrt_hs sigma)).adjoint :=
  column_factorization_of_hasSum _ _ _ (mixed_prepared_sqrt_series U rho sigma)

end Inflation.Bosonic

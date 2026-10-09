import Mukanov.Bosonic.FiniteEnergyConverse
import Mukanov.Bosonic.TraceMaps
import Mukanov.Bosonic.UnitaryChannels

/-! Actual affine quadrature implementations transport mixed-state moments.
The implementation premise refers to the original unbounded coefficient graphs.
The output energy and covariance are conclusions. Constructing a model-specific
implementer and deriving its graph action from Weyl intertwining are separate tasks. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace Mukanov.Bosonic
open Filter Topology InnerProductSpace
open scoped ComplexOrder ENNReal BigOperators

lemma unitary_conjugation_comp {ι κ : Type*}
    (U : FockSpace ι ≃ₗᵢ[ℂ] FockSpace κ) (A : FockOperator ι) :
    fockUnitaryChannel U A =
      ((U : FockSpace ι →L[ℂ] FockSpace κ).comp A).comp
        (U.symm : FockSpace κ →L[ℂ] FockSpace ι) := by
  ext x
  rfl

lemma unitary_trace_all_inputs {ι κ : Type*}
    (U : FockSpace ι ≃ₗᵢ[ℂ] FockSpace κ) (A : FockOperator ι)
    (hA : IsFockTraceClass A) : fockTrace (fockUnitaryChannel U A) = fockTrace A := by
  have h := FockTraceClass.isometryPush_trace U.toLinearIsometry ⟨A, hA⟩
  change fockTrace (((U : FockSpace ι →L[ℂ] FockSpace κ).comp A).comp
    (U : FockSpace ι →L[ℂ] FockSpace κ).adjoint) = fockTrace A at h
  rw [U.adjoint_eq_symm] at h
  simpa only [unitary_conjugation_comp] using h

lemma unitary_sqrt_transport {ι κ : Type*}
    (U : FockSpace ι ≃ₗᵢ[ℂ] FockSpace κ) (A : FockOperator ι) (hA : 0 ≤ A) :
    CFC.sqrt (fockUnitaryChannel U A) = fockUnitaryChannel U (CFC.sqrt A) := by
  rw [CFC.sqrt_eq_iff _ _ (map_nonneg (fockUnitaryChannel U) hA)
    (map_nonneg (fockUnitaryChannel U) (CFC.sqrt_nonneg A))]
  rw [← map_mul, CFC.sqrt_mul_sqrt_self A hA]

lemma unitary_hs_transport {ι κ : Type*}
    (U : FockSpace ι ≃ₗᵢ[ℂ] FockSpace κ) (A : FockOperator ι)
    (hA : IsFockHilbertSchmidt A) : IsFockHilbertSchmidt (fockUnitaryChannel U A) := by
  rw [unitary_conjugation_comp]
  exact (hs_right_ideal _ _ (hs_left_ideal _ A hA).1).1

lemma unitary_hs_gram_transport {ι κ : Type*}
    (U : FockSpace ι ≃ₗᵢ[ℂ] FockSpace κ) (A B : FockOperator ι)
    (hA : IsFockHilbertSchmidt A) (hB : IsFockHilbertSchmidt B) :
    fockHSInner (fockUnitaryChannel U A) (fockUnitaryChannel U B) = fockHSInner A B := by
  have he : (fockUnitaryChannel U A).adjoint.comp (fockUnitaryChannel U B) =
      fockUnitaryChannel U (A.adjoint.comp B) := by
    change star (fockUnitaryChannel U A) * fockUnitaryChannel U B =
      fockUnitaryChannel U (star A * B)
    rw [map_mul, map_star]
  rw [hs_inner_eq_trace, he, unitary_trace_all_inputs U _
    (hs_product_trace_class_norm A B hA hB).1, hs_inner_eq_trace]

lemma hs_finite_sum {J ι κ : Type*} (s : Finset J)
    (F : J → FockSpace ι →L[ℂ] FockSpace κ)
    (hF : ∀ j ∈ s, IsFockHilbertSchmidt (F j)) :
    IsFockHilbertSchmidt (∑ j ∈ s, F j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, IsFockHilbertSchmidt,
      ContinuousLinearMap.zero_apply, norm_zero, zero_pow (by decide : 2 ≠ 0)]
             exact summable_zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hs_add _ _ (hF a (Finset.mem_insert_self a s))
      (ih (fun j hj => hF j (Finset.mem_insert_of_mem hj)))).1

lemma hs_inner_finite_sum_right {J ι κ : Type*} (s : Finset J)
    (A : FockSpace ι →L[ℂ] FockSpace κ) (F : J → FockSpace ι →L[ℂ] FockSpace κ)
    (hA : IsFockHilbertSchmidt A) (hF : ∀ j ∈ s, IsFockHilbertSchmidt (F j)) :
    fockHSInner A (∑ j ∈ s, F j) = ∑ j ∈ s, fockHSInner A (F j) := by
  simp only [fockHSInner, ContinuousLinearMap.sum_apply, inner_sum]
  exact Summable.tsum_finsetSum (fun j hj => hs_inner_summable A (F j) hA (hF j hj))

lemma hs_inner_finite_sum_left {J ι κ : Type*} (s : Finset J)
    (F : J → FockSpace ι →L[ℂ] FockSpace κ) (A : FockSpace ι →L[ℂ] FockSpace κ)
    (hF : ∀ j ∈ s, IsFockHilbertSchmidt (F j)) (hA : IsFockHilbertSchmidt A) :
    fockHSInner (∑ j ∈ s, F j) A = ∑ j ∈ s, fockHSInner (F j) A := by
  simp only [fockHSInner, ContinuousLinearMap.sum_apply, sum_inner]
  exact Summable.tsum_finsetSum (fun j hj => hs_inner_summable (F j) A (hF j hj) hA)

lemma hs_inner_affine_right {ι κ : Type*} (A B C : FockSpace ι →L[ℂ] FockSpace κ)
    (hA : IsFockHilbertSchmidt A) (hB : IsFockHilbertSchmidt B) (hC : IsFockHilbertSchmidt C) :
    fockHSInner A (B + C) = fockHSInner A B + fockHSInner A C := by
  simpa only [fockHSInner, ContinuousLinearMap.add_apply, inner_add_right] using
    (hs_inner_summable A B hA hB).tsum_add (hs_inner_summable A C hA hC)

end Mukanov.Bosonic

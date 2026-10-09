import Inflation.Bosonic.HilbertSchmidtRows

/-! Hilbert--Schmidt and operator norm control, on the original Fock maps.
The trace-class inclusion uses the existing CFC polar factorization. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace
open scoped ComplexOrder ENNReal

/-- Reconstruct a bounded map from the rows of its actual adjoint. -/
theorem hs_row_reconstruction {ι κ : Type*}
    (A : FockSpace ι →L[ℂ] FockSpace κ) (hA : IsFockHilbertSchmidt A) :
    fockRowOperator (fun j => A.adjoint (ket j)) (hs_adjoint A hA).1 = A := by
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext j
  change inner ℂ (A.adjoint (ket j)) x = A x j
  rw [ContinuousLinearMap.adjoint_inner_left,ket_inner]

/-- Operator norm is bounded by the Hilbert--Schmidt norm, not confused
with the paper's spectral-norm notation. -/
theorem hs_operator_norm_le {ι κ : Type*}
    (A : FockSpace ι →L[ℂ] FockSpace κ) (hA : IsFockHilbertSchmidt A) :
    ‖A‖ ≤ fockHSNorm A := by
  apply ContinuousLinearMap.opNorm_le_bound _ (hs_norm_nonneg A)
  intro x
  have hb := fock_row_vector_bound (fun j => A.adjoint (ket j)) (hs_adjoint A hA).1 x
  have he := congrArg (fun B : FockSpace ι →L[ℂ] FockSpace κ => B x)
    (hs_row_reconstruction A hA)
  change fockRowVector (fun j => A.adjoint (ket j)) (hs_adjoint A hA).1 x = A x at he
  rw [he] at hb
  change ‖A x‖ ≤ fockHSNorm A.adjoint * ‖x‖ at hb
  simpa only [(hs_adjoint A hA).2] using hb

/-- Every original trace-class operator is Hilbert--Schmidt, with norm
at most its original CFC trace norm. No new completion is substituted. -/
theorem trace_class_is_hs {ι : Type*} (A : FockOperator ι)
    (hA : IsFockTraceClass A) :
    IsFockHilbertSchmidt A ∧ fockHSNorm A ≤ fockTraceNorm A := by
  obtain ⟨P,Q,hP,hQ,hPQ,hbound⟩ := trace_class_hs_factorization A hA
  have h := hs_left_ideal P.adjoint Q hQ
  change IsFockHilbertSchmidt (P.adjoint * Q) ∧
    fockHSNorm (P.adjoint * Q) ≤ ‖P.adjoint‖ * fockHSNorm Q at h
  rw [← hPQ] at h
  refine ⟨h.1,h.2.trans ?_⟩
  exact (mul_le_mul_of_nonneg_right
    ((hs_operator_norm_le P.adjoint (hs_adjoint P hP).1).trans_eq (hs_adjoint P hP).2)
    (hs_norm_nonneg Q)).trans hbound

end Inflation.Bosonic

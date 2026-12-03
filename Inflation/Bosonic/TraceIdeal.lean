import Inflation.Bosonic.HilbertSchmidt

/-! The existing CFC trace norm has the genuine trace-ideal estimates.
Polar factorization and Hilbert--Schmidt Cauchy--Schwarz replace the false
noncommutative assertion |A+B| <= |A|+|B|. -/
noncomputable section
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace
open scoped ComplexOrder ENNReal CStarAlgebra NonUnitalContinuousFunctionalCalculus

lemma hs_product_diagonal {ι κ : Type*} (P Q : FockSpace ι →L[ℂ] FockSpace κ) (i : ι) :
    inner ℂ (ket i) ((P.adjoint.comp Q) (ket i))=
      inner ℂ (P (ket i)) (Q (ket i)) := by
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right]

/-- A product of two actual Hilbert--Schmidt maps is in the original
CFC trace-class domain, with the sharp product norm estimate. -/
theorem hs_product_trace_class_norm {ι κ : Type*} (P Q : FockSpace ι →L[ℂ] FockSpace κ)
    (hP : IsFockHilbertSchmidt P) (hQ : IsFockHilbertSchmidt Q) :
    IsFockTraceClass (P.adjoint.comp Q) ∧
    fockTraceNorm (P.adjoint.comp Q)≤fockHSNorm P*fockHSNorm Q := by
  let T : FockOperator ι := P.adjoint.comp Q
  obtain ⟨U,hU,hT,habs⟩ := exists_fock_polar_contraction T
  have hPU := hs_right_ideal P U hP
  have hs := hs_inner_summable (P.comp U) Q hPU.1 hQ
  have he : CFC.abs T=(P.comp U).adjoint.comp Q := by
    rw [habs,ContinuousLinearMap.adjoint_comp]
    change U.adjoint.comp (P.adjoint.comp Q)=(U.adjoint.comp P.adjoint).comp Q
    rfl
  have hdiag : ∀ i,(inner ℂ (ket i) (CFC.abs T (ket i))).re=
      (inner ℂ ((P.comp U) (ket i)) (Q (ket i))).re := by
    intro i
    rw [he,hs_product_diagonal]
  have htc : IsFockTraceClass T := by
    have hsre : Summable (fun i=>(inner ℂ ((P.comp U) (ket i)) (Q (ket i))).re) := by
      simpa using Complex.reCLM.summable hs
    simpa only [IsFockTraceClass,hdiag] using hsre
  refine ⟨htc,?_⟩
  have hn : fockTraceNorm T=(∑' i,inner ℂ ((P.comp U) (ket i)) (Q (ket i))).re := by
    unfold fockTraceNorm
    rw [tsum_congr hdiag]
    have hh := Complex.reCLM.map_tsum hs
    simpa only [Complex.reCLM_apply] using hh.symm
  have hpu : fockHSNorm (P.comp U)≤fockHSNorm P :=
    hPU.2.trans (by nlinarith [hs_norm_nonneg P])
  calc
    fockTraceNorm T = _ := hn
    _ ≤ ‖∑' i,inner ℂ ((P.comp U) (ket i)) (Q (ket i))‖ := Complex.re_le_norm _
    _ ≤ fockHSNorm (P.comp U)*fockHSNorm Q := hs_inner_bound _ _ hPU.1 hQ
    _ ≤ fockHSNorm P*fockHSNorm Q := mul_le_mul_of_nonneg_right hpu (hs_norm_nonneg Q)

lemma hs_product_trace {ι κ : Type*} (P Q : FockSpace ι →L[ℂ] FockSpace κ)
    (hP : IsFockHilbertSchmidt P) (hQ : IsFockHilbertSchmidt Q) :
    Summable (fun i=>inner ℂ (ket i) ((P.adjoint.comp Q) (ket i))) ∧
    ‖fockTrace (P.adjoint.comp Q)‖≤fockHSNorm P*fockHSNorm Q := by
  exact ⟨by simpa only [hs_product_diagonal] using hs_inner_summable P Q hP hQ,
    by simpa only [fockTrace,hs_product_diagonal] using hs_inner_bound P Q hP hQ⟩

/-- Every trace-class operator, not only self-adjoint ones, has a summable
complex trace diagonal. The trace is the existing canonical-basis trace. -/
theorem fock_trace_diagonal_summable {ι : Type*} (T : FockOperator ι)
    (ht : IsFockTraceClass T) : Summable (fun i=>inner ℂ (ket i) (T (ket i))) := by
  obtain ⟨P,Q,hP,hQ,hT,hbound⟩ := trace_class_hs_factorization T ht
  rw [hT]
  exact (hs_product_trace P Q hP hQ).1

theorem norm_fock_trace_le {ι : Type*} (T : FockOperator ι) (ht : IsFockTraceClass T) :
    ‖fockTrace T‖≤fockTraceNorm T := by
  obtain ⟨P,Q,hP,hQ,hT,hbound⟩ := trace_class_hs_factorization T ht
  calc
    _ = ‖fockTrace (P.adjoint.comp Q)‖ := by rw [hT];rfl
    _ ≤ fockHSNorm P*fockHSNorm Q := (hs_product_trace P Q hP hQ).2
    _ ≤ _ := hbound

/-- Actual left ideal inequality with no unproved norm or multiplication
instance on an abstract replacement space. -/
theorem fock_trace_class_left_ideal {ι : Type*} (A T : FockOperator ι)
    (ht : IsFockTraceClass T) :
    IsFockTraceClass (A*T) ∧ fockTraceNorm (A*T)≤‖A‖*fockTraceNorm T := by
  obtain ⟨P,Q,hP,hQ,hT,hbound⟩ := trace_class_hs_factorization T ht
  have ha := hs_right_ideal P A.adjoint hP
  have hprod := hs_product_trace_class_norm (P.comp A.adjoint) Q ha.1 hQ
  have he : (P.comp A.adjoint).adjoint.comp Q=A*T := by
    rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_adjoint,hT]
    exact mul_assoc _ _ _
  rw [he] at hprod
  refine ⟨hprod.1,?_⟩
  have hh : fockHSNorm (P.comp A.adjoint)≤fockHSNorm P*‖A‖ := by
    simpa only [ContinuousLinearMap.adjoint.norm_map] using ha.2
  calc
    _ ≤ fockHSNorm (P.comp A.adjoint)*fockHSNorm Q := hprod.2
    _ ≤ (fockHSNorm P*‖A‖)*fockHSNorm Q :=
      mul_le_mul_of_nonneg_right hh (hs_norm_nonneg Q)
    _ = ‖A‖*(fockHSNorm P*fockHSNorm Q) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hbound (norm_nonneg A)

theorem fock_trace_class_right_ideal {ι : Type*} (T B : FockOperator ι)
    (ht : IsFockTraceClass T) :
    IsFockTraceClass (T*B) ∧ fockTraceNorm (T*B)≤fockTraceNorm T*‖B‖ := by
  obtain ⟨P,Q,hP,hQ,hT,hbound⟩ := trace_class_hs_factorization T ht
  have hb := hs_right_ideal Q B hQ
  have hprod := hs_product_trace_class_norm P (Q.comp B) hP hb.1
  have he : P.adjoint.comp (Q.comp B)=T*B := by rw [hT];exact (mul_assoc _ _ _).symm
  rw [he] at hprod
  refine ⟨hprod.1,?_⟩
  calc
    _ ≤ fockHSNorm P*fockHSNorm (Q.comp B) := hprod.2
    _ ≤ fockHSNorm P*(fockHSNorm Q*‖B‖) :=
      mul_le_mul_of_nonneg_left hb.2 (hs_norm_nonneg P)
    _ = (fockHSNorm P*fockHSNorm Q)*‖B‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hbound (norm_nonneg B)

theorem fock_trace_class_two_sided_ideal {ι : Type*} (A T B : FockOperator ι)
    (ht : IsFockTraceClass T) :
    IsFockTraceClass (A*T*B) ∧ fockTraceNorm (A*T*B)≤‖A‖*fockTraceNorm T*‖B‖ := by
  have hL := fock_trace_class_left_ideal A T ht
  have hR := fock_trace_class_right_ideal (A*T) B hL.1
  exact ⟨hR.1,hR.2.trans (mul_le_mul_of_nonneg_right hL.2 (norm_nonneg B))⟩

/-- The bounded-observable trace pairing for the same CFC trace norm. -/
theorem fock_trace_pairing_bound {ι : Type*} (A T : FockOperator ι)
    (ht : IsFockTraceClass T) : ‖fockTrace (A*T)‖≤‖A‖*fockTraceNorm T := by
  have h := fock_trace_class_left_ideal A T ht
  exact (norm_fock_trace_le (A*T) h.1).trans h.2

end Inflation.Bosonic

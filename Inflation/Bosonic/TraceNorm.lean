import Inflation.Bosonic.TraceIdeal

/-! Additive and adjoint closure of the original trace class. -/
noncomputable section
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace
open scoped ComplexOrder ENNReal CStarAlgebra NonUnitalContinuousFunctionalCalculus

lemma fock_trace_abs {ι : Type*} (T : FockOperator ι) (ht : IsFockTraceClass T) :
    fockTrace (CFC.abs T)=(fockTraceNorm T : ℂ) := by
  have ha : IsFockTraceClass (CFC.abs T) := by
    simpa only [IsFockTraceClass,CFC.cfcAbs_cfcAbs] using ht
  simpa only [fockTraceNorm,CFC.cfcAbs_cfcAbs] using
    positive_trace_eq_norm (CFC.abs T) (CFC.abs_nonneg T) ha

lemma fock_trace_add_of_summable {ι : Type*} (A B : FockOperator ι)
    (ha : Summable (fun i=>inner ℂ (ket i) (A (ket i))))
    (hb : Summable (fun i=>inner ℂ (ket i) (B (ket i)))) :
    fockTrace (A+B)=fockTrace A+fockTrace B := by
  simpa only [fockTrace,ContinuousLinearMap.add_apply,inner_add_right] using ha.tsum_add hb

/-- CFC positivity supplies the diagonal of |A+B|, while the polar factor
reduces summability to the two already trace-class summands. -/
theorem fock_trace_class_add {ι : Type*} (A B : FockOperator ι)
    (ha : IsFockTraceClass A) (hb : IsFockTraceClass B) : IsFockTraceClass (A+B) := by
  obtain ⟨U,hU,hforward,hreverse⟩ := exists_fock_polar_contraction (A+B)
  have hUA := fock_trace_class_left_ideal (star U) A ha
  have hUB := fock_trace_class_left_ideal (star U) B hb
  have hsA := fock_trace_diagonal_summable (star U*A) hUA.1
  have hsB := fock_trace_diagonal_summable (star U*B) hUB.1
  have he : CFC.abs (A+B)=star U*A+star U*B := by rw [hreverse,mul_add]
  have hs : Summable (fun i=>(inner ℂ (ket i) ((star U*A+star U*B) (ket i))).re) := by
    have hc := Complex.reCLM.summable (hsA.add hsB)
    simpa [ContinuousLinearMap.add_apply,inner_add_right] using hc
  simpa only [IsFockTraceClass,he] using hs

theorem fock_trace_add {ι : Type*} (A B : FockOperator ι)
    (ha : IsFockTraceClass A) (hb : IsFockTraceClass B) :
    fockTrace (A+B)=fockTrace A+fockTrace B :=
  fock_trace_add_of_summable A B (fock_trace_diagonal_summable A ha)
    (fock_trace_diagonal_summable B hb)

/-- The sharp triangle inequality is a TRACE estimate, not a false Loewner
inequality for absolute values of noncommuting operators. -/
theorem fock_trace_norm_add_le {ι : Type*} (A B : FockOperator ι)
    (ha : IsFockTraceClass A) (hb : IsFockTraceClass B) :
    fockTraceNorm (A+B)≤fockTraceNorm A+fockTraceNorm B := by
  have hab := fock_trace_class_add A B ha hb
  obtain ⟨U,hU,hforward,hreverse⟩ := exists_fock_polar_contraction (A+B)
  have hUA := fock_trace_class_left_ideal (star U) A ha
  have hUB := fock_trace_class_left_ideal (star U) B hb
  have he : CFC.abs (A+B)=star U*A+star U*B := by rw [hreverse,mul_add]
  have hn : ‖star U‖≤1 := by
    change ‖U.adjoint‖≤1
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact hU
  calc
    fockTraceNorm (A+B) = (fockTrace (CFC.abs (A+B))).re := by rw [fock_trace_abs _ hab];rfl
    _ = (fockTrace (star U*A)+fockTrace (star U*B)).re := by rw [he,fock_trace_add _ _ hUA.1 hUB.1]
    _ ≤ ‖fockTrace (star U*A)‖+‖fockTrace (star U*B)‖ :=
      add_le_add (Complex.re_le_norm _) (Complex.re_le_norm _)
    _ ≤ ‖star U‖*fockTraceNorm A+‖star U‖*fockTraceNorm B :=
      add_le_add (fock_trace_pairing_bound _ _ ha) (fock_trace_pairing_bound _ _ hb)
    _ ≤ fockTraceNorm A+fockTraceNorm B := by
      have h1 := mul_le_mul_of_nonneg_right hn (fock_trace_norm_nonneg A)
      have h2 := mul_le_mul_of_nonneg_right hn (fock_trace_norm_nonneg B)
      simpa only [one_mul] using add_le_add h1 h2

lemma fock_trace_class_star_le {ι : Type*} (T : FockOperator ι)
    (ht : IsFockTraceClass T) : IsFockTraceClass (star T) ∧ fockTraceNorm (star T)≤fockTraceNorm T := by
  obtain ⟨P,Q,hP,hQ,hT,hbound⟩ := trace_class_hs_factorization T ht
  have hp := hs_product_trace_class_norm Q P hQ hP
  have he : star T=Q.adjoint*P := by
    rw [hT,star_mul,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_adjoint]
  rw [he]
  exact ⟨hp.1,hp.2.trans (by simpa only [mul_comm] using hbound)⟩

theorem fock_trace_class_star {ι : Type*} (T : FockOperator ι) (ht : IsFockTraceClass T) :
    IsFockTraceClass (star T) ∧ fockTraceNorm (star T)=fockTraceNorm T := by
  have h1 := fock_trace_class_star_le T ht
  have h2 := fock_trace_class_star_le (star T) h1.1
  exact ⟨h1.1,le_antisymm h1.2 (by simpa only [star_star] using h2.2)⟩

theorem fock_trace_class_sub {ι : Type*} (A B : FockOperator ι)
    (ha : IsFockTraceClass A) (hb : IsFockTraceClass B) : IsFockTraceClass (A-B) := by
  have hn : IsFockTraceClass (-B) := by simpa using fock_trace_class_smul (-1:ℂ) B hb
  simpa only [sub_eq_add_neg] using fock_trace_class_add A (-B) ha hn

theorem fock_trace_smul {ι : Type*} (z : ℂ) (T : FockOperator ι) (ht : IsFockTraceClass T) :
    fockTrace (z • T)=z*fockTrace T := by
  have hs := fock_trace_diagonal_summable T ht
  simpa only [fockTrace,ContinuousLinearMap.smul_apply,inner_smul_right] using hs.tsum_mul_left z

theorem fock_trace_sub {ι : Type*} (A B : FockOperator ι)
    (ha : IsFockTraceClass A) (hb : IsFockTraceClass B) : fockTrace (A-B)=fockTrace A-fockTrace B := by
  have hsA := fock_trace_diagonal_summable A ha
  have hsB := fock_trace_diagonal_summable B hb
  simpa only [fockTrace,ContinuousLinearMap.sub_apply,inner_sub_right] using hsA.tsum_sub hsB

theorem fock_trace_star {ι : Type*} (T : FockOperator ι) (ht : IsFockTraceClass T) :
    fockTrace (star T)=star (fockTrace T) := by
  have he : ∀ i,inner ℂ (ket i) ((star T) (ket i))=star (inner ℂ (ket i) (T (ket i))) := by
    intro i
    rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right,← inner_conj_symm]
    rfl
  simp only [fockTrace,he]
  exact RCLike.conjCLE.map_tsum.symm

end Inflation.Bosonic

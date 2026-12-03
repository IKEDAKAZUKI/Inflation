import Inflation.Bosonic.TraceBanach

/-! Rank-one trace norms and convergent nuclear representations of the same
trace-class operators. These representations imply finite-rank density. -/
noncomputable section
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace
open scoped ComplexOrder ENNReal CStarAlgebra NonUnitalContinuousFunctionalCalculus

lemma fock_inner_self {ι : Type*} (x : FockSpace ι) :
    inner ℂ x x=((‖x‖^2 : ℝ):ℂ) := by
  rw [inner_self_eq_norm_sq_to_K]
  norm_cast

lemma fock_rank_one_mul {ι : Type*} (u v x y : FockSpace ι) :
    rankOne ℂ u v*rankOne ℂ x y=inner ℂ v x • rankOne ℂ u y :=
  rankOne_comp_rankOne u v x y

lemma fock_rank_one_abs {ι : Type*} (u v : FockSpace ι) :
    CFC.abs (rankOne ℂ u v)=((‖u‖/‖v‖ : ℝ):ℂ) • rankOne ℂ v v := by
  by_cases hv : v=0
  · subst v
    simp
  have hn : ‖v‖≠0 := norm_ne_zero_iff.mpr hv
  have hc : (0:ℂ)≤((‖u‖/‖v‖ : ℝ):ℂ) := by
    exact_mod_cast div_nonneg (norm_nonneg u) (norm_nonneg v)
  rw [CFC.abs,CFC.sqrt_eq_iff _ _ (star_mul_self_nonneg _)
    (smul_nonneg hc (rank_one_nonneg v))]
  rw [ContinuousLinearMap.star_eq_adjoint,adjoint_rankOne,fock_rank_one_mul,fock_inner_self]
  simp only [smul_mul_assoc,mul_smul_comm,smul_smul,fock_rank_one_mul,fock_inner_self]
  congr 1
  have h : (‖u‖/‖v‖)*((‖u‖/‖v‖)*‖v‖^2)=‖u‖^2 := by field_simp
  exact_mod_cast h

/-- Full rank-one norm, including nonpositive off-diagonal operators. -/
theorem fock_rank_one_trace_class_norm {ι : Type*} (u v : FockSpace ι) :
    IsFockTraceClass (rankOne ℂ u v) ∧ fockTraceNorm (rankOne ℂ u v)=‖u‖*‖v‖ := by
  have hs := rank_one_trace_class v
  have hscaled := fock_trace_class_smul ((‖u‖/‖v‖ : ℝ):ℂ) (rankOne ℂ v v) hs
  have hc : (0:ℂ)≤((‖u‖/‖v‖ : ℝ):ℂ) := by
    exact_mod_cast div_nonneg (norm_nonneg u) (norm_nonneg v)
  have ht : IsFockTraceClass (rankOne ℂ u v) := by
    simpa only [IsFockTraceClass,CFC.abs_of_nonneg _ (smul_nonneg hc (rank_one_nonneg v)),
      fock_rank_one_abs] using hscaled
  refine ⟨ht,?_⟩
  have he : fockTraceNorm (rankOne ℂ u v)=
      fockTraceNorm (((‖u‖/‖v‖ : ℝ):ℂ) • rankOne ℂ v v) := by
    simp only [fockTraceNorm,fock_rank_one_abs,CFC.abs_of_nonneg _ (smul_nonneg hc (rank_one_nonneg v))]
  rw [he,fock_trace_norm_smul _ _ hs,rank_one_trace_norm,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (norm_nonneg u) (norm_nonneg v))]
  by_cases hv : v=0
  · simp [hv]
  · field_simp [norm_ne_zero_iff.mpr hv]

lemma fock_rank_one_trace {ι : Type*} (u v : FockSpace ι) :
    fockTrace (rankOne ℂ u v)=inner ℂ v u := by
  have hh := (fockBasis ι).hasSum_inner_mul_inner v u
  have he : ∀ i,inner ℂ (ket i) (rankOne ℂ u v (ket i))=
      inner ℂ v (ket i)*inner ℂ (ket i) u := by
    intro i
    rw [rankOne_apply,inner_smul_right]
  exact (tsum_congr he).trans hh.tsum_eq

namespace FockTraceClass

def rankOneOp {ι : Type*} (u v : FockSpace ι) : FockTraceClass ι :=
  ⟨rankOne ℂ u v,(fock_rank_one_trace_class_norm u v).1⟩

@[simp] theorem rankOneOp_val {ι : Type*} (u v : FockSpace ι) :
    (rankOneOp u v).val=rankOne ℂ u v := rfl

@[simp] theorem rankOneOp_norm {ι : Type*} (u v : FockSpace ι) :
    ‖rankOneOp u v‖=‖u‖*‖v‖ := (fock_rank_one_trace_class_norm u v).2

@[simp] theorem rankOneOp_trace {ι : Type*} (u v : FockSpace ι) :
    trace (rankOneOp u v)=inner ℂ v u := fock_rank_one_trace u v

end FockTraceClass

lemma hs_column_norm_product_summable {ι κ : Type*}
    (A B : FockSpace ι →L[ℂ] FockSpace κ)
    (hA : IsFockHilbertSchmidt A) (hB : IsFockHilbertSchmidt B) :
    Summable (fun i=>‖A (ket i)‖*‖B (ket i)‖) ∧
    (∑' i,‖A (ket i)‖*‖B (ket i)‖)≤fockHSNorm A*fockHSNorm B := by
  have hh := lp.tsum_mul_le_mul_norm (by
    rw [Real.holderConjugate_iff]
    norm_num : (2:ℝ≥0∞).toReal.HolderConjugate (2:ℝ≥0∞).toReal)
    (hsColumns A hA) (hsColumns B hB)
  rw [hs_columns_norm,hs_columns_norm] at hh
  exact hh

/-- A trace-norm convergent nuclear series with no new assumptions. The
vectors may have infinite support, but each term is an actual rank-one map. -/
theorem fock_trace_class_nuclear_series {ι : Type*} (T : FockTraceClass ι) :
    ∃ u v : ι → FockSpace ι,
      Summable (fun i=>‖u i‖*‖v i‖) ∧
      (∑' i,‖u i‖*‖v i‖)≤‖T‖ ∧
      HasSum (fun i=>FockTraceClass.rankOneOp (u i) (v i)) T := by
  obtain ⟨P,Q,hP,hQ,hT,hbudget⟩ := trace_class_hs_factorization T.val T.property
  have hp := hs_adjoint P hP
  have hq := hs_adjoint Q hQ
  have hn := hs_column_norm_product_summable P.adjoint Q.adjoint hp.1 hq.1
  have hs : Summable (fun i=>FockTraceClass.rankOneOp (P.adjoint (ket i)) (Q.adjoint (ket i))) := by
    apply Summable.of_norm
    simpa only [FockTraceClass.rankOneOp_norm] using hn.1
  refine ⟨fun i=>P.adjoint (ket i),fun i=>Q.adjoint (ket i),hn.1,?_,?_⟩
  · exact hn.2.trans (by simpa only [hp.2,hq.2,FockTraceClass.norm_eq] using hbudget)
  · have he : (∑' i,FockTraceClass.rankOneOp (P.adjoint (ket i)) (Q.adjoint (ket i)))=T := by
      apply FockTraceClass.ext
      apply ContinuousLinearMap.ext
      intro x
      have ht := ((ContinuousLinearMap.apply ℂ (FockSpace ι) x).comp
        FockTraceClass.toOperator).hasSum hs.hasSum
      have hbase : HasSum (fun i=>(Q x i) • ket i) (Q x) := (fockBasis ι).hasSum_repr (Q x)
      have hsrc := P.adjoint.hasSum hbase
      have hfun : ∀ i,rankOne ℂ (P.adjoint (ket i)) (Q.adjoint (ket i)) x=
          (Q x i) • P.adjoint (ket i) := by
        intro i
        rw [rankOne_apply,ContinuousLinearMap.adjoint_inner_left,ket_inner]
      have htarget : HasSum (fun i=>(Q x i) • P.adjoint (ket i)) (T.val x) := by
        rw [hT]
        change HasSum (fun i=>(Q x i) • P.adjoint (ket i)) (P.adjoint (Q x))
        simpa only [map_smul] using hsrc
      apply HasSum.unique _ htarget
      simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.apply_apply,
        FockTraceClass.toOperator_apply,FockTraceClass.rankOneOp_val,hfun] using ht
    exact he ▸ hs.hasSum

/-- Density by literal FINITE sums of rank-one trace-class operators. -/
theorem finite_rank_trace_norm_dense {ι : Type*} (T : FockTraceClass ι) :
    ∃ u v : ι → FockSpace ι,
      Tendsto (fun s : Finset ι=>∑ i∈s,FockTraceClass.rankOneOp (u i) (v i)) atTop (𝓝 T) := by
  obtain ⟨u,v,hs,hb,hT⟩ := fock_trace_class_nuclear_series T
  exact ⟨u,v,hT⟩

end Inflation.Bosonic

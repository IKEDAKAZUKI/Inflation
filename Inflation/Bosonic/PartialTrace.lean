import Inflation.Bosonic.FockSlices

/-! The genuine partial trace on the same CFC Banach trace class. The sum
converges in trace norm for EVERY input, with norm at most one. -/
noncomputable section
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace
open scoped ComplexOrder ENNReal

lemma nonneg_square_sum_product {κ : Type*} (f g : κ → ℝ) {a b : ℝ}
    (hf : ∀ k,0 ≤ f k) (hg : ∀ k,0 ≤ g k) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hsf : HasSum (fun k=>f k^2) (a^2)) (hsg : HasSum (fun k=>g k^2) (b^2)) :
    Summable (fun k=>f k*g k) ∧ (∑' k,f k*g k) ≤ a*b := by
  let F : lp (fun _ : κ=>ℝ) 2 := ⟨f,memℓp_gen (by simpa using hsf.summable)⟩
  let G : lp (fun _ : κ=>ℝ) 2 := ⟨g,memℓp_gen (by simpa using hsg.summable)⟩
  have hnF : ‖F‖=a := by
    have hh := lp.norm_rpow_eq_tsum (by norm_num : 0<(2:ℝ≥0∞).toReal) F
    have he : ‖F‖^2=a^2 := by simpa [F,Real.norm_eq_abs,sq_abs,hsf.tsum_eq] using hh
    nlinarith [norm_nonneg F]
  have hnG : ‖G‖=b := by
    have hh := lp.norm_rpow_eq_tsum (by norm_num : 0<(2:ℝ≥0∞).toReal) G
    have he : ‖G‖^2=b^2 := by simpa [G,Real.norm_eq_abs,sq_abs,hsg.tsum_eq] using hh
    nlinarith [norm_nonneg G]
  have hh := lp.tsum_mul_le_mul_norm (by
    rw [Real.holderConjugate_iff];norm_num : (2:ℝ≥0∞).toReal.HolderConjugate (2:ℝ≥0∞).toReal) F G
  simpa only [F,G,Real.norm_eq_abs,abs_of_nonneg (hf _),abs_of_nonneg (hg _),hnF,hnG] using hh

namespace FockTraceClass

def partialTraceTerm {ι κ : Type*} (e : κ) : FockTraceClass (ι × κ) →L[ℂ] FockTraceClass ι :=
  sandwich (fockSlice e) (fockSlice e).adjoint

/-- Summable trace norms from HS factorization and a double Parseval sum.
No operator-order triangle inequality or trace-class compactness is assumed. -/
theorem partial_trace_terms_norm {ι κ : Type*} (T : FockTraceClass (ι × κ)) :
    Summable (fun e : κ=>‖partialTraceTerm e T‖) ∧
    (∑' e : κ,‖partialTraceTerm e T‖) ≤ ‖T‖ := by
  obtain ⟨P,Q,hP,hQ,hT,hbudget⟩ := trace_class_hs_factorization T.val T.property
  have hterm e : ‖partialTraceTerm e T‖ ≤
      fockHSNorm (P.comp (fockSlice e).adjoint)*fockHSNorm (Q.comp (fockSlice e).adjoint) := by
    have hh := hs_product_trace_class_norm (P.comp (fockSlice e).adjoint)
      (Q.comp (fockSlice e).adjoint) (hs_slice_adjoint P hP e) (hs_slice_adjoint Q hQ e)
    have he : (P.comp (fockSlice e).adjoint).adjoint.comp (Q.comp (fockSlice e).adjoint)=
        ((fockSlice e).comp T.val).comp (fockSlice e).adjoint := by
      rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_adjoint,hT]
      rfl
    simpa only [partialTraceTerm,norm_eq,sandwich_val,he] using hh.2
  have hb := nonneg_square_sum_product
    (fun e : κ=>fockHSNorm (P.comp (fockSlice e).adjoint))
    (fun e : κ=>fockHSNorm (Q.comp (fockSlice e).adjoint))
    (fun _=>hs_norm_nonneg _) (fun _=>hs_norm_nonneg _) (hs_norm_nonneg P) (hs_norm_nonneg Q)
    (hs_slice_square_sum P hP) (hs_slice_square_sum Q hQ)
  have hs := hb.1.of_nonneg_of_le (fun e=>norm_nonneg (partialTraceTerm e T)) hterm
  exact ⟨hs,(hs.tsum_le_tsum hterm hb.1).trans (hb.2.trans hbudget)⟩

/-- Actual trace-norm convergent Kraus sum for reduction of the environment. -/
def partialTrace {ι κ : Type*} : FockTraceClass (ι × κ) →L[ℂ] FockTraceClass ι :=
  ({toFun:=fun T=>∑' e : κ,partialTraceTerm e T,
    map_add':=by
      intro T S
      simp only [map_add]
      exact ((partial_trace_terms_norm T).1.of_norm).tsum_add ((partial_trace_terms_norm S).1.of_norm),
    map_smul':=by
      intro z T
      simp only [map_smul]
      exact ((partial_trace_terms_norm T).1.of_norm.hasSum.const_smul z).tsum_eq} : FockTraceClass (ι × κ) →ₗ[ℂ] FockTraceClass ι).mkContinuous 1 (by
        intro T
        calc
          _ ≤ ∑' e,‖partialTraceTerm e T‖ := norm_tsum_le_tsum_norm (partial_trace_terms_norm T).1
          _ ≤ 1*‖T‖ := by simpa only [one_mul] using (partial_trace_terms_norm T).2)

lemma partial_trace_hasSum {ι κ : Type*} (T : FockTraceClass (ι × κ)) :
    HasSum (fun e : κ=>partialTraceTerm e T) (partialTrace T) :=
  (partial_trace_terms_norm T).1.of_norm.hasSum

lemma partial_trace_norm_le {ι κ : Type*} (T : FockTraceClass (ι × κ)) : ‖partialTrace T‖ ≤ ‖T‖ :=
  (norm_tsum_le_tsum_norm (partial_trace_terms_norm T).1).trans (partial_trace_terms_norm T).2

@[simp] theorem partial_trace_term_coefficient {ι κ : Type*} (T : FockTraceClass (ι × κ))
    (e : κ) (i j : ι) :
    inner ℂ (ket i) ((partialTraceTerm e T).val (ket j))=
      inner ℂ (ket (i,e)) (T.val (ket (j,e))) := by
  simp only [partialTraceTerm,sandwich_val,ContinuousLinearMap.comp_apply,fock_slice_adjoint_ket,
    ket_inner,fock_slice_apply]

/-- Literal matrix coefficients of the actual bounded reduction map. -/
theorem partial_trace_coefficient {ι κ : Type*} (T : FockTraceClass (ι × κ)) (i j : ι) :
    HasSum (fun e : κ=>inner ℂ (ket (i,e)) (T.val (ket (j,e))))
      (inner ℂ (ket i) ((partialTrace T).val (ket j))) := by
  have h := ((innerSL ℂ (ket i)).comp
    ((ContinuousLinearMap.apply ℂ (FockSpace ι) (ket j)).comp toOperator)).hasSum (partial_trace_hasSum T)
  change HasSum (fun e=>inner ℂ (ket i) ((partialTraceTerm e T).val (ket j)))
    (inner ℂ (ket i) ((partialTrace T).val (ket j))) at h
  simpa only [partial_trace_term_coefficient] using h

/-- Trace preservation is valid for every trace-class input, not only states. -/
theorem partial_trace_trace {ι κ : Type*} (T : FockTraceClass (ι × κ)) :
    trace (partialTrace T)=trace T := by
  have h := trace.hasSum (partial_trace_hasSum T)
  have hdiag : HasSum (fun p : ι × κ=>inner ℂ (ket p) (T.val (ket p))) (trace T) :=
    (fock_trace_diagonal_summable T.val T.property).hasSum
  have hswap : HasSum (fun p : κ × ι=>inner ℂ (ket (p.2,p.1)) (T.val (ket (p.2,p.1)))) (trace T) :=
    (Equiv.prodComm κ ι).hasSum_iff.mpr hdiag
  have hsum : HasSum (fun e : κ=>trace (partialTraceTerm e T)) (trace T) := by
    apply hswap.prod_fiberwise
    intro e
    have he : HasSum (fun i=>inner ℂ (ket i) ((partialTraceTerm e T).val (ket i)))
        (trace (partialTraceTerm e T)) :=
      (fock_trace_diagonal_summable (partialTraceTerm e T).val (partialTraceTerm e T).property).hasSum
    simpa only [partial_trace_term_coefficient] using he
  exact h.unique hsum

/-- Positive cone closedness is used only after the actual operator limit. -/
theorem partial_trace_nonneg {ι κ : Type*} (T : FockTraceClass (ι × κ))
    (hT : 0 ≤ T.val) : 0 ≤ (partialTrace T).val := by
  have h := toOperator.hasSum (partial_trace_hasSum T)
  have hp : ∀ e : κ,0 ≤ (partialTraceTerm e T).val := fun e=>sandwich_nonneg _ _ hT
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds h
    (fun s=>Finset.sum_nonneg (fun e he=>hp e))

@[simp] theorem partial_trace_rankOne {ι κ : Type*} (u v : FockSpace (ι × κ)) :
    HasSum (fun e : κ=>rankOneOp (fockSlice e u) (fockSlice e v)) (partialTrace (rankOneOp u v)) := by
  simpa only [partialTraceTerm,sandwich_rankOne,ContinuousLinearMap.adjoint_adjoint] using
    partial_trace_hasSum (rankOneOp u v)

end FockTraceClass

/-- The actual reduced density, with all three defining properties proved. -/
def partialTraceDensity {ι κ : Type*} (rho : FockDensity (ι × κ)) : FockDensity ι where
  operator:=(FockTraceClass.partialTrace (FockTraceClass.ofDensity rho)).val
  traceClass:=(FockTraceClass.partialTrace (FockTraceClass.ofDensity rho)).property
  positive:=FockTraceClass.partial_trace_nonneg _ rho.positive
  trace_one:=(FockTraceClass.partial_trace_trace (FockTraceClass.ofDensity rho)).trans rho.trace_one

end Inflation.Bosonic

import Inflation.Bosonic.PartialTrace
import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap
import Mathlib.Analysis.Normed.Lp.lpHolder

/-! The actual bounded-observable amplification A tensor I, separate from
the trace-class Schrödinger reduction. The two are paired by the actual trace. -/
noncomputable section
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace
open scoped ComplexOrder ENNReal CStarAlgebra

/-- Isometric grouping of the joint Hilbert coordinates into environment slices. -/
def fockSliceCollection {ι κ : Type*} (x : FockSpace (ι × κ)) : lp (fun _ : κ=>FockSpace ι) 2 :=
  ⟨fun e=>fockSlice e x,memℓp_gen (by simpa using (fock_slice_square_sum x).summable)⟩

lemma fock_slice_collection_norm {ι κ : Type*} (x : FockSpace (ι × κ)) :
    ‖fockSliceCollection x‖=‖x‖ := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : 0<(2:ℝ≥0∞).toReal) (fockSliceCollection x)
  have he : ‖fockSliceCollection x‖^2=‖x‖^2 := by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,fockSliceCollection,(fock_slice_square_sum x).tsum_eq] using h
  nlinarith [norm_nonneg x,norm_nonneg (fockSliceCollection x)]

def fockSliceIsometry {ι κ : Type*} :
    FockSpace (ι × κ) →ₗᵢ[ℂ] lp (fun _ : κ=>FockSpace ι) 2 where
  toFun:=fockSliceCollection
  map_add':=by intro x y;apply lp.ext;funext e;exact map_add (fockSlice e) x y
  map_smul':=by intro z x;apply lp.ext;funext e;exact map_smul (fockSlice e) z x
  norm_map':=fock_slice_collection_norm

lemma fock_slice_ket {ι κ : Type*} [DecidableEq κ] (i : ι) (e f : κ) :
    fockSlice e (ket (i,f))=if e=f then ket i else 0 := by
  classical
  apply lp.ext;funext j
  simp only [fock_slice_apply,ket_apply,Prod.mk.injEq]
  by_cases h : e=f <;> simp [h,eq_comm]

lemma slice_isometry_adjoint_coefficient {ι κ : Type*}
    (y : lp (fun _ : κ=>FockSpace ι) 2) (i : ι) (e : κ) :
    fockSliceIsometry.toContinuousLinearMap.adjoint y (i,e)=y e i := by
  classical
  rw [← ket_inner,ContinuousLinearMap.adjoint_inner_right]
  change (∑' f : κ,inner ℂ (fockSlice f (ket (i,e))) (y f))=y e i
  simp only [fock_slice_ket]
  rw [tsum_eq_single e]
  · simp [ket_inner]
  · intro f hf
    simp [hf]

/-- Construct A tensor I using bounded maps on l2 columns and the actual
adjoint of the grouping isometry, not an unproved tensor-product field. -/
def fockAmplifyOperator {ι κ : Type*} (A : FockOperator ι) : FockOperator (ι × κ) :=
  (fockSliceIsometry.toContinuousLinearMap.adjoint.comp
    (lp.mapCLM 2 (fun _ : κ=>A) (norm_nonneg A) (fun _=>le_rfl))).comp
    fockSliceIsometry.toContinuousLinearMap

@[simp] theorem fock_amplify_apply {ι κ : Type*} (A : FockOperator ι)
    (x : FockSpace (ι × κ)) (i : ι) (e : κ) :
    fockAmplifyOperator A x (i,e)=A (fockSlice e x) i := by
  change fockSliceIsometry.toContinuousLinearMap.adjoint
    (lp.mapCLM 2 (fun _ : κ=>A) (norm_nonneg A) (fun _=>le_rfl) (fockSliceIsometry x)) (i,e)=_
  rw [slice_isometry_adjoint_coefficient]
  rfl

@[simp] theorem fock_slice_amplify {ι κ : Type*} (A : FockOperator ι)
    (x : FockSpace (ι × κ)) (e : κ) :
    fockSlice e (fockAmplifyOperator A x)=A (fockSlice e x) := by
  apply lp.ext;funext i;exact fock_amplify_apply A x i e

lemma fock_amplify_inner {ι κ : Type*} (A : FockOperator ι) (x y : FockSpace (ι × κ)) :
    inner ℂ x (fockAmplifyOperator A y)=∑' e : κ,inner ℂ (fockSlice e x) (A (fockSlice e y)) := by
  have h := (fock_slice_inner_sum x (fockAmplifyOperator A y)).tsum_eq
  simpa only [fock_slice_amplify] using h.symm

lemma fock_amplify_star {ι κ : Type*} (A : FockOperator ι) :
    fockAmplifyOperator (κ:=κ) (star A)=star (fockAmplifyOperator A) := by
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  change inner ℂ x (fockAmplifyOperator A.adjoint y)=
    inner ℂ x ((fockAmplifyOperator (κ:=κ) A).adjoint y)
  rw [ContinuousLinearMap.adjoint_inner_right,fock_amplify_inner]
  have h := (fock_slice_inner_sum (fockAmplifyOperator A x) y).tsum_eq.symm
  rw [h]
  simp only [fock_slice_amplify,ContinuousLinearMap.adjoint_inner_right]

/-- Actual unital star-algebra homomorphism on bounded observables. -/
def fockAmplify {ι κ : Type*} : FockOperator ι →⋆ₐ[ℂ] FockOperator (ι × κ) where
  toFun:=fockAmplifyOperator
  map_zero':=by
    apply ContinuousLinearMap.ext;intro x;apply lp.ext;funext p;rcases p with ⟨i,e⟩
    simp only [fock_amplify_apply,ContinuousLinearMap.zero_apply,lp.coeFn_zero,Pi.zero_apply]
  map_one':=by
    apply ContinuousLinearMap.ext;intro x;apply lp.ext;funext p;rcases p with ⟨i,e⟩
    simp only [fock_amplify_apply,ContinuousLinearMap.one_apply,fock_slice_apply]
  map_add':=by
    intro A B;apply ContinuousLinearMap.ext;intro x;apply lp.ext;funext p;rcases p with ⟨i,e⟩
    simp only [fock_amplify_apply,ContinuousLinearMap.add_apply,lp.coeFn_add,Pi.add_apply]
  map_mul':=by
    intro A B;apply ContinuousLinearMap.ext;intro x;apply lp.ext;funext p;rcases p with ⟨i,e⟩
    simp only [ContinuousLinearMap.mul_apply,fock_amplify_apply,fock_slice_amplify]
  commutes':=by
    intro z;apply ContinuousLinearMap.ext;intro x;apply lp.ext;funext p;rcases p with ⟨i,e⟩
    simp [fock_amplify_apply,Algebra.algebraMap_eq_smul_one,fock_slice_apply]
  map_star':=fock_amplify_star

/-- Complete positivity is mathlib's operator-algebra CP predicate. -/
def fockAmplifyCP {ι κ : Type*} : FockOperator ι →CP FockOperator (ι × κ) :=
  CompletelyPositiveMapClass.toCompletelyPositiveLinearMap fockAmplify

/-- Continuous trace pairing: system observable on the reduced state equals
its actual tensor amplification on the joint state, for ALL trace-class T. -/
theorem partial_trace_duality {ι κ : Type*} (A : FockOperator ι) (T : FockTraceClass (ι × κ)) :
    fockTrace (A*(FockTraceClass.partialTrace T).val)=fockTrace (fockAmplify A*T.val) := by
  let L : FockTraceClass (ι × κ) →L[ℂ] ℂ := FockTraceClass.trace.comp
    ((FockTraceClass.sandwich A 1).comp FockTraceClass.partialTrace)
  let R : FockTraceClass (ι × κ) →L[ℂ] ℂ := FockTraceClass.trace.comp (FockTraceClass.sandwich (fockAmplify A) 1)
  obtain ⟨u,v,hs,hb,hT⟩ := fock_trace_class_nuclear_series T
  have he : ∀ i,L (FockTraceClass.rankOneOp (u i) (v i))=R (FockTraceClass.rankOneOp (u i) (v i)) := by
    intro i
    have hsum := (FockTraceClass.trace.comp (FockTraceClass.sandwich A 1)).hasSum
      (FockTraceClass.partial_trace_rankOne (u i) (v i))
    have hs' : HasSum (fun e : κ=>inner ℂ (fockSlice e (v i)) (A (fockSlice e (u i))))
        (L (FockTraceClass.rankOneOp (u i) (v i))) := by
      simpa only [L,ContinuousLinearMap.comp_apply,FockTraceClass.sandwich_rankOne,
        ContinuousLinearMap.adjoint_one,ContinuousLinearMap.one_apply,FockTraceClass.rankOneOp_trace] using hsum
    have hr : R (FockTraceClass.rankOneOp (u i) (v i))=inner ℂ (v i) (fockAmplify A (u i)) := by
      simp only [R,ContinuousLinearMap.comp_apply,FockTraceClass.sandwich_rankOne,
        ContinuousLinearMap.adjoint_one,ContinuousLinearMap.one_apply,FockTraceClass.rankOneOp_trace]
    rw [hr]
    change L (FockTraceClass.rankOneOp (u i) (v i))=inner ℂ (v i) (fockAmplifyOperator A (u i))
    rw [fock_amplify_inner]
    exact hs'.tsum_eq.symm
  have hL := L.hasSum hT
  have hR := R.hasSum hT
  simp only [he] at hL
  exact hL.unique hR

end Inflation.Bosonic

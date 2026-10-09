import Mukanov.Bosonic.FockAmplification
import Mukanov.Bosonic.PureLossChannel

/-! Heisenberg observables and Schrödinger states have opposite directions.
Trace duality proves ultraweak (trace-pairing) normality. Complete positivity
is stated explicitly for every finite operator-block quadratic form. -/
noncomputable section
namespace Mukanov.Bosonic
open Filter Topology InnerProductSpace
open scoped ComplexOrder ENNReal CStarAlgebra

/-- The standard positivity test for a finite matrix of Hilbert operators.
The vectors are unrestricted Hilbert vectors, not basis or Gaussian tests. -/
def FockPositiveBlock {ι : Type*} {d : ℕ} (M : Fin d → Fin d → FockOperator ι) : Prop :=
  (∀ i j,star (M j i)=M i j) ∧
  (∀ x : Fin d → FockSpace ι,0 ≤ (∑ i,∑ j,inner ℂ (x i) (M i j (x j))).re)

/-- Actual tensor amplification preserves every finite positive operator block. -/
theorem fock_amplify_positive_block {ι κ : Type*} {d : ℕ}
    (M : Fin d → Fin d → FockOperator ι) (hM : FockPositiveBlock M) :
    FockPositiveBlock (fun i j=>fockAmplify (κ:=κ) (M i j)) := by
  refine ⟨?_,?_⟩
  · intro i j
    rw [← map_star,hM.1 i j]
  intro x
  have hij i j : HasSum (fun e : κ=>inner ℂ (fockSlice e (x i)) (M i j (fockSlice e (x j))))
      (inner ℂ (x i) (fockAmplify (M i j) (x j))) := by
    change HasSum (fun e : κ=>inner ℂ (fockSlice e (x i)) (M i j (fockSlice e (x j))))
      (inner ℂ (x i) (fockAmplifyOperator (M i j) (x j)))
    simpa only [fock_slice_amplify] using
      fock_slice_inner_sum (x i) (fockAmplifyOperator (M i j) (x j))
  have h := hasSum_sum (fun i (_ : i ∈ Finset.univ)=>
    hasSum_sum (fun j (_ : j ∈ Finset.univ)=>hij i j))
  have hr := Complex.reCLM.hasSum h
  change HasSum (fun e : κ=>(∑ i,∑ j,inner ℂ (fockSlice e (x i))
    (M i j (fockSlice e (x j)))).re)
    (∑ i,∑ j,inner ℂ (x i) (fockAmplify (M i j) (x j))).re at hr
  rw [← hr.tsum_eq]
  exact tsum_nonneg (fun e=>hM.2 (fun i=>fockSlice e (x i)))

/-- Actual compression of bounded observables; no trace-class restriction
is placed on the observable. -/
def fockCompress {ι κ : Type*} (V : FockSpace ι →L[ℂ] FockSpace κ) :
    FockOperator κ →ₗ[ℂ] FockOperator ι where
  toFun:=fun A=>V.adjoint.comp (A.comp V)
  map_add':=by intro A B;ext x;simp [map_add]
  map_smul':=by intro z A;ext x;simp [map_smul]

lemma fock_compress_inner {ι κ : Type*} (V : FockSpace ι →L[ℂ] FockSpace κ)
    (A : FockOperator κ) (x y : FockSpace ι) :
    inner ℂ x (fockCompress V A y)=inner ℂ (V x) (A (V y)) := by
  change inner ℂ x (V.adjoint (A (V y)))=_
  exact ContinuousLinearMap.adjoint_inner_right _ _ _


lemma fock_compress_star {ι κ : Type*} (V : FockSpace ι →L[ℂ] FockSpace κ)
    (A : FockOperator κ) : fockCompress V (star A)=star (fockCompress V A) := by
  change V.adjoint.comp ((star A).comp V)=star (V.adjoint.comp (A.comp V))
  simp only [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint]
  rfl

lemma fock_compress_positive_block {ι κ : Type*} {d : ℕ}
    (V : FockSpace ι →L[ℂ] FockSpace κ) (M : Fin d → Fin d → FockOperator κ)
    (hM : FockPositiveBlock M) : FockPositiveBlock (fun i j=>fockCompress V (M i j)) := by
  refine ⟨?_,?_⟩
  · intro i j
    rw [← fock_compress_star,hM.1 i j]
  intro x
  simpa only [fock_compress_inner] using hM.2 (fun i=>V (x i))

lemma isometry_compress_one {ι κ : Type*} (V : FockSpace ι →ₗᵢ[ℂ] FockSpace κ) :
    fockCompress V.toContinuousLinearMap 1=1 := by
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  rw [fock_compress_inner]
  simpa only [ContinuousLinearMap.one_apply,LinearIsometry.coe_toContinuousLinearMap] using V.inner_map_map x y

/-- Pairing on every trace-class input, proved first on actual rank-one
maps and then by the trace-norm nuclear series. -/
theorem isometry_trace_duality {ι κ : Type*} (V : FockSpace ι →ₗᵢ[ℂ] FockSpace κ)
    (A : FockOperator κ) (T : FockTraceClass ι) :
    fockTrace (A*(FockTraceClass.isometryPush V T).val)=
      fockTrace (fockCompress V.toContinuousLinearMap A*T.val) := by
  let L : FockTraceClass ι →L[ℂ] ℂ := FockTraceClass.trace.comp
    ((FockTraceClass.sandwich A 1).comp (FockTraceClass.isometryPush V))
  let R : FockTraceClass ι →L[ℂ] ℂ := FockTraceClass.trace.comp
    (FockTraceClass.sandwich (fockCompress V.toContinuousLinearMap A) 1)
  obtain ⟨u,v,hs,hb,hT⟩ := fock_trace_class_nuclear_series T
  have he : ∀ i,L (FockTraceClass.rankOneOp (u i) (v i))=R (FockTraceClass.rankOneOp (u i) (v i)) := by
    intro i
    simp only [L,R,ContinuousLinearMap.comp_apply,FockTraceClass.isometryPush_rankOne,
      FockTraceClass.sandwich_rankOne,ContinuousLinearMap.adjoint_one,ContinuousLinearMap.one_apply,
      FockTraceClass.rankOneOp_trace,fock_compress_inner]
    rfl
  have hL := L.hasSum hT
  have hR := R.hasSum hT
  simp only [he] at hL
  exact hL.unique hR

/-- The Heisenberg direction acts on bounded observables, not on densities. -/
def pureLossHeisenberg {κ : Type*} (eta : ℝ) (h0 : 0 ≤ eta) (h1 : eta ≤ 1) :
    FockOperator (ℕ × κ) →ₗ[ℂ] FockOperator (ℕ × κ) :=
  (fockCompress (pureLossIsometry eta h0 h1).toContinuousLinearMap).comp
    fockAmplify.toLinearMap

theorem pure_loss_trace_duality {κ : Type*} (eta : ℝ) (h0 : 0 ≤ eta) (h1 : eta ≤ 1)
    (A : FockOperator (ℕ × κ)) (T : FockTraceClass (ℕ × κ)) :
    fockTrace (A*(FockTraceClass.pureLoss eta h0 h1 T).val)=
      fockTrace (pureLossHeisenberg eta h0 h1 A*T.val) := by
  change fockTrace (A*(FockTraceClass.partialTrace (FockTraceClass.isometryPush
    (pureLossIsometry eta h0 h1) T)).val)=_
  rw [partial_trace_duality,isometry_trace_duality]
  rfl

theorem pure_loss_heisenberg_unital {κ : Type*} (eta : ℝ) (h0 : 0 ≤ eta) (h1 : eta ≤ 1) :
    pureLossHeisenberg (κ:=κ) eta h0 h1 1=1 := by
  change fockCompress (pureLossIsometry eta h0 h1).toContinuousLinearMap (fockAmplify 1)=1
  rw [map_one,isometry_compress_one]

/-- Full finite-block complete positivity of the actual Heisenberg map. -/
theorem pure_loss_heisenberg_completely_positive {κ : Type*} (eta : ℝ)
    (h0 : 0 ≤ eta) (h1 : eta ≤ 1) (d : ℕ)
    (M : Fin d → Fin d → FockOperator (ℕ × κ)) (hM : FockPositiveBlock M) :
    FockPositiveBlock (fun i j=>pureLossHeisenberg eta h0 h1 (M i j)) :=
  fock_compress_positive_block (pureLossIsometry eta h0 h1).toContinuousLinearMap
    (fun i j=>fockAmplify (M i j)) (fock_amplify_positive_block M hM)

/-- Ultraweak convergence is expressed by all actual trace-class pairings. -/
def FockUltraweakTendsto {ι α : Type*} (A : α → FockOperator ι)
    (F : Filter α) (B : FockOperator ι) : Prop :=
  ∀ T : FockTraceClass ι,Tendsto (fun a=>fockTrace (A a*T.val)) F (𝓝 (fockTrace (B*T.val)))

/-- Normality via the actual bounded predual, for every net and every
reference. No separate assumed normal-channel inhabitant is introduced. -/
theorem pure_loss_heisenberg_normal {κ α : Type*} (eta : ℝ) (h0 : 0 ≤ eta) (h1 : eta ≤ 1)
    (A : α → FockOperator (ℕ × κ)) (F : Filter α) (B : FockOperator (ℕ × κ))
    (h : FockUltraweakTendsto A F B) :
    FockUltraweakTendsto (fun a=>pureLossHeisenberg eta h0 h1 (A a)) F
      (pureLossHeisenberg eta h0 h1 B) := by
  intro T
  simpa only [pure_loss_trace_duality] using h (FockTraceClass.pureLoss eta h0 h1 T)


lemma trace_left_rank_one {ι : Type*} (A : FockOperator ι) (u v : FockSpace ι) :
    fockTrace (A*rankOne ℂ u v)=inner ℂ v (A u) := by
  have he : A*rankOne ℂ u v=rankOne ℂ (A u) v := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [ContinuousLinearMap.mul_apply,rankOne_apply,map_smul]
  rw [he,fock_rank_one_trace]

/-- The Heisenberg map is also operator-norm contractive, derived from the
actual trace-norm predual and its rank-one pairing, not from a declared norm. -/
theorem pure_loss_heisenberg_norm_le {κ : Type*} (eta : ℝ) (h0 : 0 ≤ eta) (h1 : eta ≤ 1)
    (A : FockOperator (ℕ × κ)) : ‖pureLossHeisenberg eta h0 h1 A‖ ≤ ‖A‖ := by
  have hp (x y : FockSpace (ℕ × κ)) :
      ‖inner ℂ x (pureLossHeisenberg eta h0 h1 A y)‖ ≤ ‖A‖*‖y‖*‖x‖ := by
    have he := pure_loss_trace_duality eta h0 h1 A (FockTraceClass.rankOneOp y x)
    rw [FockTraceClass.rankOneOp_val,trace_left_rank_one] at he
    rw [← he]
    have ht := fock_trace_pairing_bound A
      (FockTraceClass.pureLoss eta h0 h1 (FockTraceClass.rankOneOp y x)).val
      (FockTraceClass.pureLoss eta h0 h1 (FockTraceClass.rankOneOp y x)).property
    calc
      _ ≤ ‖A‖*‖FockTraceClass.pureLoss eta h0 h1 (FockTraceClass.rankOneOp y x)‖ := ht
      _ ≤ ‖A‖*‖FockTraceClass.rankOneOp y x‖ :=
        mul_le_mul_of_nonneg_left (FockTraceClass.pure_loss_norm_le eta h0 h1 _) (norm_nonneg A)
      _ = _ := by rw [FockTraceClass.rankOneOp_norm];ring
  apply (pureLossHeisenberg eta h0 h1 A).opNorm_le_bound (norm_nonneg A)
  intro y
  have h := hp (pureLossHeisenberg eta h0 h1 A y) y
  rw [fock_inner_self] at h
  have he : ‖pureLossHeisenberg eta h0 h1 A y‖^2 ≤
      ‖A‖*‖y‖*‖pureLossHeisenberg eta h0 h1 A y‖ := by
    simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (‖pureLossHeisenberg eta h0 h1 A y‖:ℝ))] using h
  by_cases hz : ‖pureLossHeisenberg eta h0 h1 A y‖=0
  · rw [hz];positivity
  · have hv := lt_of_le_of_ne (norm_nonneg (pureLossHeisenberg eta h0 h1 A y)) (Ne.symm hz)
    by_contra hbad
    have hi := mul_lt_mul_of_pos_right (lt_of_not_ge hbad) hv
    nlinarith only [he,hi]

/-- Bounded Heisenberg interface for the opposite-direction observable map. -/
def pureLossHeisenbergCLM {κ : Type*} (eta : ℝ) (h0 : 0 ≤ eta) (h1 : eta ≤ 1) :
    FockOperator (ℕ × κ) →L[ℂ] FockOperator (ℕ × κ) :=
  (pureLossHeisenberg eta h0 h1).mkContinuous 1 (by
    intro A
    simpa only [one_mul] using pure_loss_heisenberg_norm_le eta h0 h1 A)

end Mukanov.Bosonic

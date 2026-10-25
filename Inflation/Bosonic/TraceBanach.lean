import Inflation.Bosonic.TraceNorm
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic

/-! A Banach trace-class space on the original CFC summability subtype.
Completeness uses operator-norm convergence and finite diagonal sums of the
continuous CFC absolute value. No completion is left disconnected from operators. -/
noncomputable section
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace
open scoped ComplexOrder ENNReal CStarAlgebra NonUnitalContinuousFunctionalCalculus

instance fockRealIsometricCFC (ι : Type*) :
    NonUnitalIsometricContinuousFunctionalCalculus ℝ (FockOperator ι) IsSelfAdjoint := by
  convert! (IsSelfAdjoint.instNonUnitalIsometricContinuousFunctionalCalculus (A:=FockOperator ι))

lemma continuous_fock_abs_diagonal {ι : Type*} (i : ι) :
    Continuous (fun T : FockOperator ι=>(inner ℂ (ket i) (CFC.abs T (ket i))).re) := by
  have hc : Continuous (CFC.abs : FockOperator ι → FockOperator ι) := CFC.continuous_abs
  exact Complex.continuous_re.comp ((innerSL ℂ (ket i)).continuous.comp
    ((ContinuousLinearMap.apply ℂ (FockSpace ι) (ket i)).continuous.comp hc))

/-- Lower semicontinuity with an explicit finite trace-norm bound. This
proves trace-class membership of the limit rather than assuming it. -/
theorem fock_trace_class_of_operator_limit {ι α : Type*} {F : Filter α} [NeBot F]
    (A : α → FockOperator ι) (T : FockOperator ι) (C : ℝ)
    (ht : ∀ n,IsFockTraceClass (A n)) (hlim : Tendsto A F (𝓝 T))
    (hb : ∀ᶠ n in F,fockTraceNorm (A n)≤C) :
    IsFockTraceClass T ∧ fockTraceNorm T≤C := by
  have hs : ∀ s : Finset ι,∑ i∈s,(inner ℂ (ket i) (CFC.abs T (ket i))).re≤C := by
    intro s
    have hc : Continuous (fun B : FockOperator ι=>∑ i∈s,(inner ℂ (ket i) (CFC.abs B (ket i))).re) := by
      apply continuous_finsetSum
      intro i hi
      exact continuous_fock_abs_diagonal i
    apply le_of_tendsto (hc.tendsto T |>.comp hlim)
    filter_upwards [hb] with n hn
    exact ((ht n).sum_le_tsum s (fun i hi=>fock_abs_diagonal_nonneg (A n) i)).trans hn
  have htc : IsFockTraceClass T := summable_of_sum_le (fock_abs_diagonal_nonneg T) hs
  exact ⟨htc,htc.tsum_le_of_sum_le hs⟩

def fockTraceClassSubmodule (ι : Type*) : Submodule ℂ (FockOperator ι) where
  carrier := {T | IsFockTraceClass T}
  zero_mem' := by simp [IsFockTraceClass]
  add_mem' := fun ha hb=>fock_trace_class_add _ _ ha hb
  smul_mem' := fun z T hT=>fock_trace_class_smul z T hT

namespace FockTraceClass

instance {ι : Type*} : AddCommGroup (FockTraceClass ι) :=
  inferInstanceAs (AddCommGroup (fockTraceClassSubmodule ι))

instance {ι : Type*} : Module ℂ (FockTraceClass ι) :=
  inferInstanceAs (Module ℂ (fockTraceClassSubmodule ι))

instance {ι : Type*} : Norm (FockTraceClass ι) := ⟨fun T=>fockTraceNorm T.val⟩

@[simp] theorem norm_eq {ι : Type*} (T : FockTraceClass ι) : ‖T‖=fockTraceNorm T.val := rfl
@[simp] theorem val_zero {ι : Type*} : (0 : FockTraceClass ι).val=0 := rfl
@[simp] theorem val_add {ι : Type*} (A B : FockTraceClass ι) : (A+B).val=A.val+B.val := rfl
@[simp] theorem val_sub {ι : Type*} (A B : FockTraceClass ι) : (A-B).val=A.val-B.val := rfl
@[simp] theorem val_smul {ι : Type*} (z : ℂ) (A : FockTraceClass ι) : (z • A).val=z • A.val := rfl

private theorem traceNormCore (ι : Type*) : NormedSpace.Core ℂ (FockTraceClass ι) where
  norm_nonneg T := fock_trace_norm_nonneg T.val
  norm_smul z T := fock_trace_norm_smul z T.val T.property
  norm_triangle A B := fock_trace_norm_add_le A.val B.val A.property B.property
  norm_eq_zero_iff T := by
    rw [norm_eq,fock_trace_norm_eq_zero_iff T.val T.property]
    exact ⟨fun h=>Subtype.ext h,fun h=>congrArg Subtype.val h⟩

instance {ι : Type*} : NormedAddCommGroup (FockTraceClass ι) :=
  NormedAddCommGroup.ofCore (traceNormCore ι)

instance {ι : Type*} : NormedSpace ℂ (FockTraceClass ι) :=
  NormedSpace.ofCore (traceNormCore ι)

/-- The canonical inclusion into bounded operators has norm at most one. -/
def toOperator {ι : Type*} : FockTraceClass ι →L[ℂ] FockOperator ι :=
  ({toFun := Subtype.val,map_add' := fun _ _=>rfl,map_smul' := fun _ _=>rfl} :
    FockTraceClass ι →ₗ[ℂ] FockOperator ι).mkContinuous 1 (by
      intro T
      change ‖T.val‖≤1*fockTraceNorm T.val
      simpa only [one_mul] using fock_operator_norm_le_trace_norm T.val T.property)

@[simp] theorem toOperator_apply {ι : Type*} (T : FockTraceClass ι) : toOperator T=T.val := rfl

/-- Completeness is proved for actual trace-class operators, not for a new
abstract space lacking an identification with the original CFC norm. -/
instance {ι : Type*} : CompleteSpace (FockTraceClass ι) := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  have hi : UniformContinuous (fun T : FockTraceClass ι=>T.val) := (toOperator (ι:=ι)).uniformContinuous
  have huc : CauchySeq (fun n=>(u n).val) := hu.map hi
  obtain ⟨T,hT⟩ := cauchySeq_tendsto_of_complete huc
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hu 1 (by norm_num)
  have hb : ∀ᶠ n in atTop,fockTraceNorm (u n).val≤1+‖u N‖ := by
    filter_upwards [eventually_ge_atTop N] with n hn
    have hdist := hN n hn N le_rfl
    rw [dist_eq_norm] at hdist
    have htri := norm_add_le (u n-u N) (u N)
    rw [sub_add_cancel] at htri
    change ‖u n‖≤1+‖u N‖
    linarith
  have ht := fock_trace_class_of_operator_limit (fun n=>(u n).val) T (1+‖u N‖)
    (fun n=>(u n).property) hT hb
  let t : FockTraceClass ι := ⟨T,ht.1⟩
  refine ⟨t,?_⟩
  apply Metric.tendsto_atTop.mpr
  intro eps heps
  obtain ⟨K,hK⟩ := Metric.cauchySeq_iff.mp hu (eps/2) (by linarith)
  refine ⟨K,?_⟩
  intro n hn
  have hdiff : Tendsto (fun m=>(u n).val-(u m).val) atTop (𝓝 ((u n).val-T)) :=
    tendsto_const_nhds.sub hT
  have hbd : ∀ᶠ m in atTop,fockTraceNorm ((u n).val-(u m).val)≤eps/2 := by
    filter_upwards [eventually_ge_atTop K] with m hm
    have h := hK n hn m hm
    rw [dist_eq_norm] at h
    exact h.le
  have hd := fock_trace_class_of_operator_limit (fun m=>(u n).val-(u m).val)
    ((u n).val-T) (eps/2)
    (fun m=>fock_trace_class_sub _ _ (u n).property (u m).property) hdiff hbd
  rw [dist_eq_norm]
  change fockTraceNorm ((u n).val-T)<eps
  linarith [hd.2]

/-- The trace is a bounded complex linear functional on the same subtype. -/
def trace {ι : Type*} : FockTraceClass ι →L[ℂ] ℂ :=
  ({toFun := fun T=>fockTrace T.val,
    map_add' := fun A B=>fock_trace_add _ _ A.property B.property,
    map_smul' := fun z A=>fock_trace_smul z A.val A.property} : FockTraceClass ι →ₗ[ℂ] ℂ).mkContinuous 1
    (by
      intro T
      change ‖fockTrace T.val‖≤1*fockTraceNorm T.val
      simpa only [one_mul] using norm_fock_trace_le T.val T.property)

end FockTraceClass
end Inflation.Bosonic

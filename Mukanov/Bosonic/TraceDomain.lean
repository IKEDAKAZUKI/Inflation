import Mukanov.Bosonic.TMSVMoments
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! Domain-safe actual trace-class operators. The raw real-valued selector
is NOT a norm on all bounded operators. No Banach/triangle/ideal instance is
asserted before its analytic obligations have been proved. -/
noncomputable section
namespace Mukanov.Bosonic
open Filter Topology InnerProductSpace
open scoped ComplexOrder ENNReal CStarAlgebra NonUnitalContinuousFunctionalCalculus

/-- Real scalar compatibility of adjoints is derived from the complex
operator star module, not added as an axiom. -/
instance fockRealStarModule (ι : Type*) : StarModule ℝ (FockOperator ι) where
  star_smul r T := by
    change star (r • T)=r • star T
    rw [RCLike.real_smul_eq_coe_smul (K:=ℂ),star_smul,
      RCLike.real_smul_eq_coe_smul (K:=ℂ)]
    simp

/-- A finite-domain object carries its actual summability certificate. -/
def FockTraceClass (ι : Type*) := {T : FockOperator ι // IsFockTraceClass T}
namespace FockTraceClass
instance {ι : Type*} : Coe (FockTraceClass ι) (FockOperator ι) := ⟨Subtype.val⟩
def traceNorm {ι : Type*} (T : FockTraceClass ι) : ℝ := fockTraceNorm T.val
@[simp] theorem traceNorm_mk {ι : Type*} (T : FockOperator ι) (hT : IsFockTraceClass T) :
    traceNorm (⟨T,hT⟩ : FockTraceClass ι)=fockTraceNorm T := rfl
@[ext] theorem ext {ι : Type*} {S T : FockTraceClass ι} (h : S.val=T.val) : S=T := Subtype.ext h
theorem traceNorm_nonneg {ι : Type*} (T : FockTraceClass ι) : 0≤T.traceNorm := fock_trace_norm_nonneg T.val
def ofDensity {ι : Type*} (rho : FockDensity ι) : FockTraceClass ι := ⟨rho.operator,rho.traceClass⟩
end FockTraceClass

/-- Extended positive trace on a complete orthonormal basis. Unlike a real
totalized tsum, divergence is retained as infinity. -/
def extendedPositiveTrace {ι κ : Type*} (b : HilbertBasis κ ℂ (FockSpace ι))
    (A : FockOperator ι) : ℝ≥0∞ :=
  ∑' j, ENNReal.ofReal (inner ℂ (b j) (A (b j))).re

def extendedFockTraceNorm {ι : Type*} (T : FockOperator ι) : ℝ≥0∞ :=
  extendedPositiveTrace (fockBasis ι) (CFC.abs T)

lemma nonnegative_tsum_finite_iff {ι : Type*} (f : ι → ℝ) (hf : ∀ i,0≤f i) :
    (∑' i,ENNReal.ofReal (f i))≠∞ ↔ Summable f := by
  constructor
  · intro h
    have hs := ENNReal.summable_toReal h
    simpa only [ENNReal.toReal_ofReal (hf _)] using hs
  · exact Summable.tsum_ofReal_ne_top

/-- The extended selector is finite EXACTLY on the existing source domain. -/
theorem extended_trace_norm_finite_iff {ι : Type*} (T : FockOperator ι) :
    extendedFockTraceNorm T≠∞ ↔ IsFockTraceClass T :=
  nonnegative_tsum_finite_iff _ (fock_abs_diagonal_nonneg T)

theorem extended_trace_norm_eq {ι : Type*} (T : FockOperator ι) (hT : IsFockTraceClass T) :
    extendedFockTraceNorm T=ENNReal.ofReal (fockTraceNorm T) :=
  (ENNReal.ofReal_tsum_of_nonneg (fock_abs_diagonal_nonneg T) hT).symm

/-- A regression against treating the unrestricted totalized sum as a norm. -/
theorem infinite_identity_not_trace_class (ι : Type*) [Infinite ι] :
    ¬IsFockTraceClass (1 : FockOperator ι) := by
  classical
  have ha : CFC.abs (1 : FockOperator ι)=1 := CFC.abs_of_nonneg _ zero_le_one
  simp only [IsFockTraceClass,ha,ContinuousLinearMap.one_apply,ket_inner]
  have he : ∀ i : ι, (ket i i).re=1 := by intro i; simp
  simp only [he]
  intro hs
  have hf : Finite ι := Finite.of_summable_const (by norm_num : (0:ℝ)<1) hs
  exact not_finite ι

theorem infinite_identity_raw_trace_norm_zero (ι : Type*) [Infinite ι] :
    fockTraceNorm (1 : FockOperator ι)=0 :=
  tsum_eq_zero_of_not_summable (infinite_identity_not_trace_class ι)

theorem infinite_identity_extended_trace_norm_top (ι : Type*) [Infinite ι] :
    extendedFockTraceNorm (1 : FockOperator ι)=∞ := by
  by_contra h
  exact infinite_identity_not_trace_class ι ((extended_trace_norm_finite_iff _).mp h)

/-- The positive quadratic form is the norm square of the ACTUAL square root. -/
lemma positive_inner_sqrt {ι : Type*} (A : FockOperator ι) (hA : 0≤A) (x : FockSpace ι) :
    inner ℂ x (A x)=((‖CFC.sqrt A x‖^2 : ℝ):ℂ) := by
  have hsa : IsSelfAdjoint (CFC.sqrt A) := (CFC.sqrt_nonneg A).isSelfAdjoint
  have hprod : star (CFC.sqrt A)*CFC.sqrt A=A := by
    rw [hsa.star_eq,CFC.sqrt_mul_sqrt_self A hA]
  nth_rw 1 [← hprod]
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right,inner_self_eq_norm_sq_to_K]
  norm_cast

lemma positive_trace_diagonal_summable {ι : Type*} (A : FockOperator ι)
    (hA : 0≤A) (hTC : IsFockTraceClass A) :
    Summable (fun i=>inner ℂ (ket i) (A (ket i))) := by
  have hs : Summable (fun i=>‖CFC.sqrt A (ket i)‖^2) := by
    simpa only [IsFockTraceClass,CFC.abs_of_nonneg A hA,
      positive_inner_sqrt A hA,Complex.ofReal_re] using hTC
  simpa [positive_inner_sqrt A hA] using Complex.ofRealCLM.summable hs

theorem positive_trace_eq_norm {ι : Type*} (A : FockOperator ι)
    (hA : 0≤A) (hTC : IsFockTraceClass A) :
    fockTrace A=(fockTraceNorm A : ℂ) := by
  have hs := positive_trace_diagonal_summable A hA hTC
  have hre := Complex.reCLM.map_tsum hs
  have him : (fockTrace A).im=0 := by
    have hi : ∀ i,(inner ℂ (ket i) (A (ket i))).im=0 := by
      intro i
      rw [positive_inner_sqrt A hA]
      exact Complex.ofReal_im _
    have hh := Complex.imCLM.map_tsum hs
    change (fockTrace A).im=(∑' i,(inner ℂ (ket i) (A (ket i))).im) at hh
    simpa only [hi,tsum_zero] using hh
  apply Complex.ext
  · simpa [fockTrace,fockTraceNorm,CFC.abs_of_nonneg A hA] using hre
  · simpa using him

/-- Faithfulness is proved on the finite domain, not claimed for the raw
selector outside that domain (where the identity regression applies). -/
theorem fock_trace_norm_eq_zero_iff {ι : Type*} (T : FockOperator ι)
    (hT : IsFockTraceClass T) : fockTraceNorm T=0 ↔ T=0 := by
  constructor
  · intro hzero
    have hz : extendedFockTraceNorm T=0 := by rw [extended_trace_norm_eq T hT,hzero,ENNReal.ofReal_zero]
    have hdiag : ∀ i,(inner ℂ (ket i) (CFC.abs T (ket i))).re=0 := by
      intro i
      have hi := (ENNReal.tsum_eq_zero.mp hz) i
      exact le_antisymm (ENNReal.ofReal_eq_zero.mp hi) (fock_abs_diagonal_nonneg T i)
    have hroot : CFC.sqrt (CFC.abs T)=0 := by
      apply operator_ext_ket
      intro i
      have hi := hdiag i
      rw [positive_inner_sqrt _ (CFC.abs_nonneg T),Complex.ofReal_re] at hi
      simpa using (norm_eq_zero.mp (sq_eq_zero_iff.mp hi))
    have habs : CFC.abs T=0 := by
      rw [← CFC.sqrt_mul_sqrt_self (CFC.abs T) (CFC.abs_nonneg T),hroot,zero_mul]
    exact CFC.abs_eq_zero_iff.mp habs
  · rintro rfl
    simp [fockTraceNorm]

theorem FockTraceClass.traceNorm_eq_zero_iff {ι : Type*} (T : FockTraceClass ι) :
    T.traceNorm=0 ↔ T.val=0 := fock_trace_norm_eq_zero_iff T.val T.property

lemma fock_abs_smul {ι : Type*} (z : ℂ) (T : FockOperator ι) :
    CFC.abs (z • T)=‖z‖ • CFC.abs T := by
  exact CFC.abs_smul z T

lemma fock_abs_smul_diagonal {ι : Type*} (z : ℂ) (T : FockOperator ι) (i : ι) :
    (inner ℂ (ket i) (CFC.abs (z • T) (ket i))).re=
      ‖z‖*(inner ℂ (ket i) (CFC.abs T (ket i))).re := by
  rw [fock_abs_smul]
  change (inner ℂ (ket i) ((‖z‖ : ℂ) • (CFC.abs T (ket i)))).re=_
  rw [inner_smul_right]
  simp [Complex.mul_re]

/-- Trace-class membership is stable under actual complex scalar multiplication. -/
theorem fock_trace_class_smul {ι : Type*} (z : ℂ) (T : FockOperator ι)
    (hT : IsFockTraceClass T) : IsFockTraceClass (z • T) := by
  simpa only [IsFockTraceClass,fock_abs_smul_diagonal] using hT.mul_left ‖z‖

theorem fock_trace_norm_smul {ι : Type*} (z : ℂ) (T : FockOperator ι)
    (hT : IsFockTraceClass T) : fockTraceNorm (z • T)=‖z‖*fockTraceNorm T := by
  simpa only [fockTraceNorm,fock_abs_smul_diagonal] using hT.tsum_mul_left ‖z‖


lemma hilbert_basis_square_summable {ι κ : Type*}
    (b : HilbertBasis κ ℂ (FockSpace ι)) (x : FockSpace ι) :
    Summable (fun j=>‖inner ℂ (b j) x‖^2) := by
  simpa [b.repr_apply_apply] using (lp.memℓp (b.repr x)).summable (by norm_num : 0<(2:ℝ≥0∞).toReal)

lemma hilbert_basis_square_sum {ι κ : Type*}
    (b : HilbertBasis κ ℂ (FockSpace ι)) (x : FockSpace ι) :
    (∑' j,‖inner ℂ (b j) x‖^2)=‖x‖^2 := by
  have hh := lp.norm_rpow_eq_tsum (by norm_num : 0<(2:ℝ≥0∞).toReal) (b.repr x)
  simpa [b.repr_apply_apply] using hh.symm

lemma hilbert_basis_extended_parseval {ι κ : Type*}
    (b : HilbertBasis κ ℂ (FockSpace ι)) (x : FockSpace ι) :
    (∑' j,ENNReal.ofReal (‖inner ℂ (b j) x‖^2))=ENNReal.ofReal (‖x‖^2) := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j=>sq_nonneg _) (hilbert_basis_square_summable b x),
    hilbert_basis_square_sum b x]

/-- Parseval and nonnegative double sums prove basis independence, including
the divergent case. No finite-dimensional spectral theorem is substituted. -/
theorem positive_extended_trace_basis_independent {ι κ η : Type*}
    (b : HilbertBasis κ ℂ (FockSpace ι)) (c : HilbertBasis η ℂ (FockSpace ι))
    (A : FockOperator ι) (hA : 0≤A) : extendedPositiveTrace b A=extendedPositiveTrace c A := by
  let Q := CFC.sqrt A
  have hsa : IsSelfAdjoint Q := (CFC.sqrt_nonneg A).isSelfAdjoint
  have he : ∀ i j,‖inner ℂ (c j) (Q (b i))‖=‖inner ℂ (b i) (Q (c j))‖ := by
    intro i j
    have hm := ContinuousLinearMap.adjoint_inner_right Q (c j) (b i)
    rw [← ContinuousLinearMap.star_eq_adjoint,hsa.star_eq] at hm
    rw [hm]
    exact norm_inner_symm _ _
  simp only [extendedPositiveTrace,positive_inner_sqrt A hA,Complex.ofReal_re]
  change (∑' i,ENNReal.ofReal (‖Q (b i)‖^2))=∑' j,ENNReal.ofReal (‖Q (c j)‖^2)
  calc
    _ = ∑' i,∑' j,ENNReal.ofReal (‖inner ℂ (c j) (Q (b i))‖^2) := by
      apply tsum_congr
      intro i
      exact (hilbert_basis_extended_parseval c (Q (b i))).symm
    _ = ∑' j,∑' i,ENNReal.ofReal (‖inner ℂ (b i) (Q (c j))‖^2) := by
      rw [ENNReal.tsum_comm]
      simp only [he]
    _ = _ := tsum_congr (fun j=>hilbert_basis_extended_parseval b (Q (c j)))

/-- Both the summability DOMAIN and the finite trace norm are basis independent. -/
theorem fock_trace_class_basis_independent {ι κ : Type*}
    (b : HilbertBasis κ ℂ (FockSpace ι)) (T : FockOperator ι) :
    (Summable (fun j=>(inner ℂ (b j) (CFC.abs T (b j))).re) ↔ IsFockTraceClass T) ∧
    (IsFockTraceClass T → (∑' j,(inner ℂ (b j) (CFC.abs T (b j))).re)=fockTraceNorm T) := by
  have hpos : ∀ j,0≤(inner ℂ (b j) (CFC.abs T (b j))).re := fun j=>
    ((ContinuousLinearMap.nonneg_iff_isPositive _).mp (CFC.abs_nonneg T)).re_inner_nonneg_right (b j)
  have he := positive_extended_trace_basis_independent b (fockBasis ι) (CFC.abs T) (CFC.abs_nonneg T)
  have hdom : Summable (fun j=>(inner ℂ (b j) (CFC.abs T (b j))).re) ↔ IsFockTraceClass T := by
    rw [← nonnegative_tsum_finite_iff _ hpos]
    change extendedPositiveTrace b (CFC.abs T)≠∞ ↔ IsFockTraceClass T
    rw [he]
    exact extended_trace_norm_finite_iff T
  refine ⟨hdom,?_⟩
  intro ht
  have hs := hdom.mpr ht
  rw [extendedPositiveTrace,← ENNReal.ofReal_tsum_of_nonneg hpos hs] at he
  change ENNReal.ofReal (∑' j,(inner ℂ (b j) (CFC.abs T (b j))).re)=extendedFockTraceNorm T at he
  rw [extended_trace_norm_eq T ht] at he
  have hh := congrArg ENNReal.toReal he
  simpa only [ENNReal.toReal_ofReal (tsum_nonneg hpos),
    ENNReal.toReal_ofReal (fock_trace_norm_nonneg T)] using hh

end Mukanov.Bosonic

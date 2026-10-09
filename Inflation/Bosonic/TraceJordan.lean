import Inflation.Bosonic.TraceDomain

/-! Domain-safe Jordan decomposition and the actual trace-norm positivity criterion. -/

noncomputable section
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace
open scoped ComplexOrder ENNReal CStarAlgebra NonUnitalContinuousFunctionalCalculus

lemma positive_diagonal_le {ι : Type*} (A B : FockOperator ι) (hAB : A≤B) (x : FockSpace ι) :
    (inner ℂ x (A x)).re≤(inner ℂ x (B x)).re := by
  have hi := ((ContinuousLinearMap.nonneg_iff_isPositive _).mp (sub_nonneg.mpr hAB)).re_inner_nonneg_right x
  change 0≤(inner ℂ x ((B-A) x)).re at hi
  simpa only [ContinuousLinearMap.sub_apply,inner_sub_right,Complex.sub_re,sub_nonneg] using hi

/-- Domination by an actual positive trace-class operator supplies the domain. -/
theorem positive_trace_class_mono {ι : Type*} (A B : FockOperator ι)
    (hA : 0≤A) (hB : 0≤B) (hAB : A≤B) (hTC : IsFockTraceClass B) : IsFockTraceClass A := by
  have hb : Summable (fun i=>(inner ℂ (ket i) (B (ket i))).re) := by
    simpa only [IsFockTraceClass,CFC.abs_of_nonneg B hB] using hTC
  have ha : Summable (fun i=>(inner ℂ (ket i) (A (ket i))).re) :=
    Summable.of_nonneg_of_le
      (fun i=>((ContinuousLinearMap.nonneg_iff_isPositive _).mp hA).re_inner_nonneg_right (ket i))
      (fun i=>positive_diagonal_le A B hAB (ket i)) hb
  simpa only [IsFockTraceClass,CFC.abs_of_nonneg A hA] using ha

theorem positive_trace_norm_mono {ι : Type*} (A B : FockOperator ι)
    (hA : 0≤A) (hB : 0≤B) (hAB : A≤B) (hTC : IsFockTraceClass B) :
    fockTraceNorm A≤fockTraceNorm B := by
  have ha := positive_trace_class_mono A B hA hB hAB hTC
  have hb := hTC
  simp only [IsFockTraceClass,CFC.abs_of_nonneg A hA,CFC.abs_of_nonneg B hB] at ha hb
  simpa only [fockTraceNorm,CFC.abs_of_nonneg A hA,CFC.abs_of_nonneg B hB] using
    ha.tsum_le_tsum (fun i=>positive_diagonal_le A B hAB (ket i)) hb

/-- The trace-class domain is additive on the positive cone. -/
theorem positive_trace_class_add {ι : Type*} (A B : FockOperator ι)
    (hA : 0≤A) (hB : 0≤B) (ha : IsFockTraceClass A) (hb : IsFockTraceClass B) :
    IsFockTraceClass (A+B) := by
  have hsA := ha
  have hsB := hb
  simp only [IsFockTraceClass,CFC.abs_of_nonneg A hA,CFC.abs_of_nonneg B hB] at hsA hsB
  simpa only [IsFockTraceClass,CFC.abs_of_nonneg (A+B) (add_nonneg hA hB),
    ContinuousLinearMap.add_apply,inner_add_right,Complex.add_re] using hsA.add hsB

theorem positive_trace_norm_add {ι : Type*} (A B : FockOperator ι)
    (hA : 0≤A) (hB : 0≤B) (ha : IsFockTraceClass A) (hb : IsFockTraceClass B) :
    fockTraceNorm (A+B)=fockTraceNorm A+fockTraceNorm B := by
  have hsA := ha
  have hsB := hb
  simp only [IsFockTraceClass,CFC.abs_of_nonneg A hA,CFC.abs_of_nonneg B hB] at hsA hsB
  simpa only [fockTraceNorm,CFC.abs_of_nonneg (A+B) (add_nonneg hA hB),
    CFC.abs_of_nonneg A hA,CFC.abs_of_nonneg B hB,
    ContinuousLinearMap.add_apply,inner_add_right,Complex.add_re] using hsA.tsum_add hsB

/-- Both genuine CFC Jordan components stay in the proved trace-class domain. -/
theorem selfadjoint_jordan_trace_class {ι : Type*} (T : FockOperator ι)
    (hT : IsSelfAdjoint T) (ht : IsFockTraceClass T) :
    IsFockTraceClass T⁺ ∧ IsFockTraceClass T⁻ := by
  have hAbs : IsFockTraceClass (CFC.abs T) := by
    simpa only [IsFockTraceClass,CFC.cfcAbs_cfcAbs] using ht
  have hsum := CFC.posPart_add_negPart T hT
  have hP : T⁺≤CFC.abs T := by rw [← hsum];exact le_add_of_nonneg_right (CFC.negPart_nonneg T)
  have hN : T⁻≤CFC.abs T := by rw [← hsum];exact le_add_of_nonneg_left (CFC.posPart_nonneg T)
  exact ⟨positive_trace_class_mono _ _ (CFC.posPart_nonneg T) (CFC.abs_nonneg T) hP hAbs,
    positive_trace_class_mono _ _ (CFC.negPart_nonneg T) (CFC.abs_nonneg T) hN hAbs⟩

/-- Trace and trace norm are derived from the actual Jordan decomposition. -/
theorem selfadjoint_trace_jordan {ι : Type*} (T : FockOperator ι)
    (hT : IsSelfAdjoint T) (ht : IsFockTraceClass T) :
    Summable (fun i=>inner ℂ (ket i) (T (ket i))) ∧
    fockTrace T=((fockTraceNorm T⁺-fockTraceNorm T⁻ : ℝ):ℂ) ∧
    fockTraceNorm T=fockTraceNorm T⁺+fockTraceNorm T⁻ := by
  have hj := selfadjoint_jordan_trace_class T hT ht
  have hP := positive_trace_diagonal_summable T⁺ (CFC.posPart_nonneg T) hj.1
  have hN := positive_trace_diagonal_summable T⁻ (CFC.negPart_nonneg T) hj.2
  have he : ∀ i,inner ℂ (ket i) (T (ket i))=
      inner ℂ (ket i) (T⁺ (ket i))-inner ℂ (ket i) (T⁻ (ket i)) := by
    intro i
    nth_rw 1 [← CFC.posPart_sub_negPart T hT]
    rw [ContinuousLinearMap.sub_apply,inner_sub_right]
  refine ⟨by simpa only [he] using hP.sub hN,?_,?_⟩
  · unfold fockTrace
    rw [tsum_congr he,hP.tsum_sub hN]
    change fockTrace T⁺-fockTrace T⁻=_
    rw [positive_trace_eq_norm T⁺ (CFC.posPart_nonneg T) hj.1,
      positive_trace_eq_norm T⁻ (CFC.negPart_nonneg T) hj.2,Complex.ofReal_sub]
  · have hsum := positive_trace_norm_add T⁺ T⁻ (CFC.posPart_nonneg T) (CFC.negPart_nonneg T) hj.1 hj.2
    simpa only [CFC.posPart_add_negPart T hT,fockTraceNorm,CFC.cfcAbs_cfcAbs] using hsum

/-- An operator-level sign criterion, not a symplectic-eigenvalue definition. -/
theorem selfadjoint_trace_one_norm {ι : Type*} (T : FockOperator ι)
    (hT : IsSelfAdjoint T) (ht : IsFockTraceClass T) (htr : fockTrace T=1) :
    1≤fockTraceNorm T ∧ (fockTraceNorm T=1 ↔ 0≤T) := by
  have hj := selfadjoint_trace_jordan T hT ht
  have hc := selfadjoint_jordan_trace_class T hT ht
  have hdiff : fockTraceNorm T⁺-fockTraceNorm T⁻=1 := by
    have hh := congrArg Complex.re (hj.2.1.symm.trans htr)
    simpa using hh
  have hp := fock_trace_norm_nonneg T⁺
  have hn := fock_trace_norm_nonneg T⁻
  refine ⟨by linarith [hj.2.2],?_⟩
  constructor
  · intro he
    have hzero : fockTraceNorm T⁻=0 := by linarith [hj.2.2]
    exact (CFC.negPart_eq_zero_iff T hT).mp ((fock_trace_norm_eq_zero_iff _ hc.2).mp hzero)
  · intro hpos
    have hzero := (CFC.negPart_eq_zero_iff T hT).mpr hpos
    have hnzero : fockTraceNorm T⁻=0 := by rw [hzero];simp [fockTraceNorm]
    linarith [hj.2.2]

/-- The logarithmic negativity vanishes exactly for a positive trace-one
self-adjoint operator ON the trace-class domain. -/
theorem selfadjoint_trace_one_log_norm {ι : Type*} (T : FockOperator ι)
    (hT : IsSelfAdjoint T) (ht : IsFockTraceClass T) (htr : fockTrace T=1) :
    0≤Real.log (fockTraceNorm T) ∧
    (Real.log (fockTraceNorm T)=0 ↔ 0≤T) ∧
    (0<Real.log (fockTraceNorm T) ↔ ¬0≤T) := by
  have h := selfadjoint_trace_one_norm T hT ht htr
  have hpos : 0<Real.log (fockTraceNorm T) ↔ ¬0≤T := by
    constructor
    · intro hl hp
      rw [h.2.mpr hp,Real.log_one] at hl
      exact lt_irrefl _ hl
    · intro hp
      apply Real.log_pos
      exact lt_of_le_of_ne h.1 (fun he=>hp (h.2.mp he.symm))
  refine ⟨Real.log_nonneg h.1,?_,hpos⟩
  constructor
  · intro hzero
    by_contra hn
    have hlt := hpos.mpr hn
    linarith
  · intro hp
    rw [h.2.mpr hp,Real.log_one]

end Inflation.Bosonic

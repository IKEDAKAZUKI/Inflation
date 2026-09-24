import Mukanov.Bosonic.LocalChannelTMSV

/-! Local post-processing bounds the SAME actual trace-class output PT.
No Gaussian characteristic function, spectral formula, or EB converse is
assumed. Increasing the TMSV logarithmic PT norm excludes CP divisibility. -/
noncomputable section
namespace Mukanov.Bosonic
open scoped ComplexOrder
open FockTraceClass
namespace FockChannel

/-- Jordan contraction and trace one control the actual logarithmic norm. -/
theorem tensor_trace_one_log_contraction {ι μ κ : Type} (C : FockChannel ι μ)
    (T : FockTraceClass (ι × κ)) (hT : IsSelfAdjoint T.val) (ht : trace T=1) :
    0≤Real.log ‖C.tensor κ T‖ ∧ Real.log ‖C.tensor κ T‖≤Real.log ‖T‖ := by
  have hc := C.tensor_selfadjoint_contraction T hT
  have ho := (selfadjoint_trace_one_norm _ hc.1 (C.tensor κ T).property
    ((C.tensor_trace κ T).trans ht)).1
  exact ⟨Real.log_nonneg ho,Real.log_le_log (lt_of_lt_of_le zero_lt_one ho) hc.2⟩

/-- Domain-safe monotonicity for a general density with trace-class PT. -/
theorem tensor_pt_log_monotone {ι μ κ : Type} (C : FockChannel ι μ)
    (rho T : FockTraceClass (ι × κ)) (hrho : IsDensity rho)
    (hPT : HasReferencePartialTranspose rho.val T.val) :
    HasReferencePartialTranspose (C.tensor κ rho).val (C.tensor κ T).val ∧
    0≤Real.log ‖C.tensor κ T‖ ∧ Real.log ‖C.tensor κ T‖≤Real.log ‖T‖ := by
  have hs := reference_pt_selfadjoint hPT hrho.1.isSelfAdjoint
  have ht : trace T=1 := (reference_pt_trace hPT).trans hrho.2
  exact ⟨C.tensor_partial_transpose rho T hPT,C.tensor_trace_one_log_contraction T hs ht⟩

/-- Composition transports the original input PT through the same maps. -/
@[simp] theorem source_tmsv_output_pt_comp (D C : FockChannel ℕ ℕ)
    (n : ℝ) (hn : 0<n) :
    sourceTMSVOutputPT (D.comp C) n hn = D.tensor ℕ (sourceTMSVOutputPT C n hn) := rfl

/-- Arbitrary local post-processing cannot increase this actual diagnostic. -/
theorem source_tmsv_log_postprocessing (D C : FockChannel ℕ ℕ)
    (n : ℝ) (hn : 0<n) :
    Real.log ‖sourceTMSVOutputPT (D.comp C) n hn‖ ≤
      Real.log ‖sourceTMSVOutputPT C n hn‖ := by
  have hd := C.source_tmsv_output_pt_domain n hn
  exact (D.tensor_trace_one_log_contraction (sourceTMSVOutputPT C n hn)
    hd.2.2.1 hd.2.2.2).2

/-- A zero diagnostic persists, without assuming PPT implies separability. -/
theorem source_tmsv_log_zero_postprocessing (D C : FockChannel ℕ ℕ)
    (n : ℝ) (hn : 0<n) (hz : Real.log ‖sourceTMSVOutputPT C n hn‖=0) :
    Real.log ‖sourceTMSVOutputPT (D.comp C) n hn‖=0 := by
  apply le_antisymm
  · exact (source_tmsv_log_postprocessing D C n hn).trans_eq hz
  · exact ((D.comp C).source_tmsv_output_log_zero_iff n hn).1

/-- Actual CP divisibility makes the fixed finite-energy diagnostic antitone. -/
theorem source_tmsv_log_antitone_of_cpDivisible (C : ℝ → FockChannel ℕ ℕ)
    (hC : IsCPDivisible C) (n : ℝ) (hn : 0<n) :
    Antitone (fun t => Real.log ‖sourceTMSVOutputPT (C t) n hn‖) := by
  intro a b hab
  change Real.log ‖sourceTMSVOutputPT (C b) n hn‖ ≤
    Real.log ‖sourceTMSVOutputPT (C a) n hn‖
  obtain ⟨D,hD⟩ := hC a b hab
  rw [hD]
  exact source_tmsv_log_postprocessing D (C a) n hn

/-- Any strict revival of this same input witness excludes CP divisibility. -/
theorem source_tmsv_log_growth_not_cpDivisible (C : ℝ → FockChannel ℕ ℕ)
    (a b : ℝ) (hab : a≤b) (n : ℝ) (hn : 0<n)
    (hg : Real.log ‖sourceTMSVOutputPT (C a) n hn‖ <
      Real.log ‖sourceTMSVOutputPT (C b) n hn‖) : ¬IsCPDivisible C := by
  intro hC
  exact (not_lt_of_ge (source_tmsv_log_antitone_of_cpDivisible C hC n hn hab)) hg

/-- The original source squeezing bounds the logarithmic norm for every map. -/
theorem source_tmsv_log_upper_bound (C : FockChannel ℕ ℕ) (n : ℝ) (hn : 0<n) :
    Real.log ‖sourceTMSVOutputPT C n hn‖ ≤
      Real.log ((1+tmsvParameter n)/(1-tmsvParameter n)) := by
  have hb := C.source_tmsv_output_pt_norm_bounds n hn
  exact Real.log_le_log (lt_of_lt_of_le zero_lt_one hb.1) hb.2

end FockChannel
end Mukanov.Bosonic

import Inflation.Bosonic.CoherentInstrument

/-! Actual complex outcome weights and the normalized state-weighted
measurement-and-preparation integral on the full trace-class space. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open MeasureTheory InnerProductSpace Filter Topology FockTraceClass
open scoped ENNReal ComplexOrder

def coherentOutcomeWeight (p : ℝ × ℝ) : FockTraceClass ℕ →L[ℂ] ℂ :=
  trace.comp (sandwich (coherentKraus (fun _ => ket 0) p)
    (coherentKraus (fun _ => ket 0) p).adjoint)

lemma coherent_weight_rank_one (p : ℝ × ℝ) (x y : FockSpace ℕ) :
    coherentOutcomeWeight p (rankOneOp x y) =
      coherentCoefficient p x * star (coherentCoefficient p y) := by
  simp only [coherentOutcomeWeight,ContinuousLinearMap.comp_apply,sandwich_rankOne,
    ContinuousLinearMap.adjoint_adjoint,rankOneOp_trace,coherent_kraus_apply,
    inner_smul_left,inner_smul_right,fock_inner_self,ket_norm,one_pow,Complex.ofReal_one,
    mul_one,starRingEnd_apply]

/-- The prepared density is weighted by the original coherent measurement. -/
theorem coherent_term_state_weight (out : ℝ × ℝ → FockSpace ℕ) (hout : Continuous out)
    (hn : ∀ p, ‖out p‖=1) (p : ℝ × ℝ) (T : FockTraceClass ℕ) :
    planeFrameTerm (coherentPlaneFrame out hout hn) p T =
      coherentOutcomeWeight p T • rankOneOp (out p) (out p) := by
  have he : planeFrameTerm (coherentPlaneFrame out hout hn) p =
      (coherentOutcomeWeight p).smulRight (rankOneOp (out p) (out p)) := by
    apply trace_map_ext_matrix_units
    intro i j
    simp only [plane_frame_term_rank_one,coherentPlaneFrame,coherent_kraus_apply,
      ContinuousLinearMap.smulRight_apply,coherent_weight_rank_one,
      rankOneOp_smul_left,rankOneOp_smul_right,smul_smul]
    congr 1
    ring
  exact congrArg (fun L : FockTraceClass ℕ →L[ℂ] FockTraceClass ℕ => L T) he

theorem coherent_state_weighted_output (out : ℝ × ℝ → FockSpace ℕ) (hout : Continuous out)
    (hn : ∀ p, ‖out p‖=1) (T : FockTraceClass ℕ) :
    Integrable (fun p : ℝ × ℝ => coherentOutcomeWeight p T • rankOneOp (out p) (out p)) ∧
      (coherentMeasurePrepare out hout hn).map T =
        ∫ p : ℝ × ℝ, coherentOutcomeWeight p T • rankOneOp (out p) (out p) := by
  have h := (plane_frame_integrable_bound (coherentPlaneFrame out hout hn) T).1
  simp_rw [coherent_term_state_weight] at h
  refine ⟨h,?_⟩
  change (∫ p : ℝ × ℝ, planeFrameTerm (coherentPlaneFrame out hout hn) p T)=_
  simp_rw [coherent_term_state_weight]

lemma coherent_weight_integrable (T : FockTraceClass ℕ) :
    Integrable (fun p : ℝ × ℝ => coherentOutcomeWeight p T) :=
  trace.integrable_comp
    (plane_frame_integrable_bound (coherentPlaneFrame (fun _ => ket 0) continuous_const
      (fun _ => ket_norm 0)) T).1

/-- Normalization holds on every complex input, and gives one on every density. -/
theorem coherent_weight_integral (T : FockTraceClass ℕ) :
    (∫ p : ℝ × ℝ, coherentOutcomeWeight p T)=trace T := by
  let A := coherentPlaneFrame (fun _ => ket 0) continuous_const (fun _ => ket_norm 0)
  change (∫ p : ℝ × ℝ, trace (planeFrameTerm A p T))=trace T
  rw [trace.integral_comp_comm (plane_frame_integrable_bound A T).1]
  exact plane_frame_map_trace A T

theorem coherent_weight_positive (p : ℝ × ℝ) (T : FockTraceClass ℕ) (hT : 0 ≤ T.val) :
    0 ≤ coherentOutcomeWeight p T := by
  let K := coherentKraus (fun _ => ket 0) p
  have hp := sandwich_nonneg K T hT
  change 0 ≤ fockTrace ((sandwich K K.adjoint T).val)
  rw [positive_trace_eq_norm _ hp (sandwich K K.adjoint T).property]
  exact_mod_cast fock_trace_norm_nonneg ((sandwich K K.adjoint T).val)

end Inflation.Bosonic

import Mukanov.Bosonic.LocalChannelPartialTranspose
import Mukanov.Bosonic.PositiveMapTraceNorm
import Mukanov.Bosonic.TMSVDomain

/-! The same finite-energy source TMSV through any actual local channel.
Its output PT is trace class by transport of the source PT, not by a false
claim that finite energy implies trace-class partial transpose. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Mukanov.Bosonic
open Filter Topology InnerProductSpace
open scoped ComplexOrder
open FockTraceClass

def sourceTMSVTracePT (n : ℝ) (hn : 0<n) : FockTraceClass (ℕ × ℕ) :=
  ⟨schmidtPartialTranspose (tmsvCoefficient (tmsvParameter n)),
    (source_tmsv_operator_bridge n hn).2.1⟩

lemma source_tmsv_trace_pt_correct (n : ℝ) (hn : 0<n) :
    HasReferencePartialTranspose (sourceTMSV n hn).operator (sourceTMSVTracePT n hn).val :=
  (source_tmsv_operator_bridge n hn).1

lemma source_tmsv_trace_pt_norm (n : ℝ) (hn : 0<n) :
    ‖sourceTMSVTracePT n hn‖ = (1+tmsvParameter n)/(1-tmsvParameter n) :=
  (source_tmsv_operator_bridge n hn).2.2.2.1

namespace FockChannel

def sourceTMSVOutput (C : FockChannel ℕ ℕ) (n : ℝ) (hn : 0<n) : FockTraceClass (ℕ × ℕ) :=
  C.tensor ℕ (ofDensity (sourceTMSV n hn))

def sourceTMSVOutputPT (C : FockChannel ℕ ℕ) (n : ℝ) (hn : 0<n) : FockTraceClass (ℕ × ℕ) :=
  C.tensor ℕ (sourceTMSVTracePT n hn)

/-- The same channel constructs both the density and its trace-class PT. -/
theorem source_tmsv_output_pt_domain (C : FockChannel ℕ ℕ) (n : ℝ) (hn : 0<n) :
    IsDensity (sourceTMSVOutput C n hn) ∧
    HasReferencePartialTranspose (sourceTMSVOutput C n hn).val (sourceTMSVOutputPT C n hn).val ∧
    IsSelfAdjoint (sourceTMSVOutputPT C n hn).val ∧
    trace (sourceTMSVOutputPT C n hn)=1 := by
  have hd := C.tensor_density (ofDensity (sourceTMSV n hn)) ⟨(sourceTMSV n hn).positive,(sourceTMSV n hn).trace_one⟩
  have hp := tensor_partial_transpose C (ofDensity (sourceTMSV n hn))
    (sourceTMSVTracePT n hn) (source_tmsv_trace_pt_correct n hn)
  exact ⟨hd,hp,reference_pt_selfadjoint hp hd.1.isSelfAdjoint,(reference_pt_trace hp).trans hd.2⟩

/-- A quantitative trace-norm bound valid without Gaussianity of the map. -/
theorem source_tmsv_output_pt_norm_bounds (C : FockChannel ℕ ℕ) (n : ℝ) (hn : 0<n) :
    1 ≤ ‖sourceTMSVOutputPT C n hn‖ ∧
    ‖sourceTMSVOutputPT C n hn‖ ≤ (1+tmsvParameter n)/(1-tmsvParameter n) := by
  have hd := source_tmsv_output_pt_domain C n hn
  have hi := reference_pt_selfadjoint (source_tmsv_trace_pt_correct n hn)
    (sourceTMSV n hn).positive.isSelfAdjoint
  exact ⟨(selfadjoint_trace_one_norm _ hd.2.2.1 (sourceTMSVOutputPT C n hn).property hd.2.2.2).1,
    (tensor_selfadjoint_contraction C (sourceTMSVTracePT n hn) hi).2.trans_eq (source_tmsv_trace_pt_norm n hn)⟩

/-- The output PT is the already constructed canonical bounded PT. -/
theorem source_tmsv_output_canonical_pt (C : FockChannel ℕ ℕ) (n : ℝ) (hn : 0<n) :
    canonicalReferencePT (sourceTMSVOutput C n hn) = (sourceTMSVOutputPT C n hn).val :=
  canonical_reference_pt_unique _ _ (source_tmsv_output_pt_domain C n hn).2.1

/-- The qualitative zero test is independent of a Williamson formula. -/
theorem source_tmsv_output_log_zero_iff (C : FockChannel ℕ ℕ) (n : ℝ) (hn : 0<n) :
    0≤Real.log ‖sourceTMSVOutputPT C n hn‖ ∧
    (Real.log ‖sourceTMSVOutputPT C n hn‖=0 ↔ 0≤canonicalReferencePT (sourceTMSVOutput C n hn)) := by
  have hd := source_tmsv_output_pt_domain C n hn
  have hj := selfadjoint_trace_one_log_norm _ hd.2.2.1 (sourceTMSVOutputPT C n hn).property hd.2.2.2
  rw [source_tmsv_output_canonical_pt]
  exact ⟨hj.1,hj.2.1⟩

/-- Actual all-reference EB implies zero logarithmic PT norm for the same
source output. The converse for general Gaussian maps is not assumed. -/
theorem eb_source_tmsv_log_zero (C : FockChannel ℕ ℕ) (hC : C.IsEntanglementBreaking)
    (n : ℝ) (hn : 0<n) : Real.log ‖sourceTMSVOutputPT C n hn‖=0 := by
  apply (source_tmsv_output_log_zero_iff C n hn).2.mpr
  exact separable_canonical_reference_pt_nonneg _
    (hC ℕ (ofDensity (sourceTMSV n hn)) ⟨(sourceTMSV n hn).positive,(sourceTMSV n hn).trace_one⟩)

end FockChannel
end Mukanov.Bosonic

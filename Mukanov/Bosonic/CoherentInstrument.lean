import Mukanov.Bosonic.PlaneInstrument
import Mukanov.Bosonic.CoherentMeasurePrepare
import Mukanov.Bosonic.CoherentEffects

/-! The state-weighted Kraus instrument uses the same normalized coherent
POVM constructed in v38, on the full complex trace-class input space. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mukanov.Bosonic
open MeasureTheory InnerProductSpace Filter Topology FockTraceClass
open scoped ENNReal ComplexOrder

theorem coherent_instrument_effect_trace (out : ℝ × ℝ → FockSpace ℕ)
    (hout : Continuous out) (hn : ∀ p, ‖out p‖=1)
    (B : Set (ℝ × ℝ)) (hB : MeasurableSet B) (T : FockTraceClass ℕ) :
    trace (planeFrameInstrument (coherentPlaneFrame out hout hn) B T) =
      boundedPairing (coherentEffect B hB) T := by
  let A := coherentPlaneFrame out hout hn
  have he : trace.comp (planeFrameInstrument A B)=boundedPairing (coherentEffect B hB) := by
    apply trace_map_ext_matrix_units
    intro i j
    change trace (∫ p in B, planeFrameTerm A p (rankOneOp (ket i) (ket j))) = _
    rw [← trace.integral_comp_comm (plane_frame_integrable_bound A (rankOneOp (ket i) (ket j))).1.integrableOn]
    simp only [plane_frame_term_rank_one,rankOneOp_trace,boundedPairing,ContinuousLinearMap.comp_apply,
      sandwich_rankOne,ContinuousLinearMap.adjoint_one,one_apply_eq_self]
    rw [coherent_effect_pairing]
    apply integral_congr_ae
    filter_upwards [(coherent_analysis_pointwise (ket i)).filter_mono ae_restrict_le,
      (coherent_analysis_pointwise (ket j)).filter_mono ae_restrict_le] with p hi hj
    rw [hi,hj]
    change inner ℂ (coherentKraus out p (ket j)) (coherentKraus out p (ket i)) =
      inner ℂ (coherentCoefficient p (ket j)) (coherentCoefficient p (ket i))
    simp only [coherent_kraus_apply,inner_smul_left,inner_smul_right,fock_inner_self,
      hn,one_pow,Complex.ofReal_one,mul_one,starRingEnd_apply,RCLike.inner_apply]
  exact congrArg (fun L : FockTraceClass ℕ →L[ℂ] ℂ => L T) he

/-- The measurement probabilities are independent of the chosen prepared state family. -/
theorem coherent_instrument_same_measurement (out1 out2 : ℝ × ℝ → FockSpace ℕ)
    (hc1 : Continuous out1) (hc2 : Continuous out2)
    (hn1 : ∀ p, ‖out1 p‖=1) (hn2 : ∀ p, ‖out2 p‖=1)
    (B : Set (ℝ × ℝ)) (hB : MeasurableSet B) (T : FockTraceClass ℕ) :
    trace (planeFrameInstrument (coherentPlaneFrame out1 hc1 hn1) B T) =
      trace (planeFrameInstrument (coherentPlaneFrame out2 hc2 hn2) B T) := by
  rw [coherent_instrument_effect_trace _ _ _ B hB,
    coherent_instrument_effect_trace _ _ _ B hB]

end Mukanov.Bosonic

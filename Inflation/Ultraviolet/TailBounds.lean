import Inflation.Ultraviolet.Tails

/-! Exact B5 tails instantiate every envelope field of the reusable UV theorem.
Only the convergence of their nonnegative SUM is a source hypothesis. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation
open MeasureTheory Set Filter Topology
open scoped Matrix.Norms.L2Operator

namespace UltravioletHypotheses
variable {d : UltravioletData} {a cK : ℝ} (h : UltravioletHypotheses d a cK)
include h

theorem exact_osc_nonneg {t : ℝ} (ht : a≤t) : 0≤d.epsOsc t :=
  exactOscillatoryTail_nonneg h.oscillatoryLocallyIntegrable h.oscillatoryPrimitiveExists ht

omit h in
theorem exact_rem_nonneg (_h : UltravioletHypotheses d a cK) (t : ℝ) : 0≤d.epsRem t :=
  setIntegral_nonneg measurableSet_Ici (fun u _ => norm_nonneg (d.Krem u))

theorem exact_turn_nonneg {t : ℝ} (ht : a≤t) : 0≤d.epsTurn t :=
  setIntegral_nonneg measurableSet_Ici (fun _u hu =>
    div_nonneg (abs_nonneg _) ((h.xMin_pos.le.trans ht).trans hu))

theorem exact_osc_antitone : AntitoneOn d.epsOsc (Ici a) :=
  exactOscillatoryTail_antitone h.oscillatoryLocallyIntegrable h.oscillatoryPrimitiveExists

theorem exact_rem_antitone : AntitoneOn d.epsRem (Ici a) := by
  intro t ht u hu htu
  apply setIntegral_mono_set ((h.remIntegrable.mono_set (Ici_subset_Ici.mpr ht)).norm)
    (Eventually.of_forall (fun _ => norm_nonneg _))
  exact Eventually.of_forall (fun z hz => htu.trans hz)

theorem exact_turn_antitone : AntitoneOn d.epsTurn (Ici a) := by
  intro t ht u hu htu
  apply setIntegral_mono_set (h.turnIntegrable.mono_set (Ici_subset_Ici.mpr ht))
  · filter_upwards [ae_restrict_mem measurableSet_Ici] with z hz
    exact div_nonneg (abs_nonneg _) (h.xMin_pos.le.trans (ht.trans hz))
  · exact Eventually.of_forall (fun z hz => htu.trans hz)

theorem exact_components_tendsto :
    Tendsto d.epsOsc atTop (𝓝 (0:ℝ)) ∧
    Tendsto d.epsRem atTop (𝓝 (0:ℝ)) ∧
    Tendsto d.epsTurn atTop (𝓝 (0:ℝ)) := by
  have hn : ∀ᶠ t in atTop,0≤d.epsOsc t ∧ 0≤d.epsRem t ∧ 0≤d.epsTurn t := by
    filter_upwards [eventually_ge_atTop a] with t ht
    exact ⟨h.exact_osc_nonneg ht,h.exact_rem_nonneg t,h.exact_turn_nonneg ht⟩
  have hb : ∀ᶠ t in atTop,d.epsOsc t≤d.epsUV t ∧ d.epsRem t≤d.epsUV t ∧ d.epsTurn t≤d.epsUV t := by
    filter_upwards [hn] with t ht
    dsimp [UltravioletData.epsUV]
    exact ⟨by linarith [ht.1,ht.2.1,ht.2.2],by linarith [ht.1,ht.2.1,ht.2.2],by linarith [ht.1,ht.2.1,ht.2.2]⟩
  exact ⟨squeeze_zero' (hn.mono (fun _ h => h.1)) (hb.mono (fun _ h => h.1)) h.epsUV_tends,
    squeeze_zero' (hn.mono (fun _ h => h.2.1)) (hb.mono (fun _ h => h.2.1)) h.epsUV_tends,
    squeeze_zero' (hn.mono (fun _ h => h.2.2)) (hb.mono (fun _ h => h.2.2)) h.epsUV_tends⟩

/-- Every error field is exactly the source tail, with all its side conditions
proved. In particular no reverse inequality between two envelopes is used. -/
theorem toUVHypotheses : UVHypotheses d.toUV a cK where
  xMin_pos := h.xMin_pos
  cK_nonneg := h.cK_nonneg
  rInf_ne_zero := h.rInf_ne_zero
  xStar_mem := h.xStar_mem
  turnLocallyIntegrable := h.turnLocallyIntegrable
  oscillatoryLocallyIntegrable := h.oscillatoryLocallyIntegrable
  r_tends := h.r_tends
  decomposition := h.decomposition
  epsOsc_nonneg := fun _ ht => h.exact_osc_nonneg ht
  epsRem_nonneg := fun t _ => h.exact_rem_nonneg t
  epsTurn_nonneg := fun _ ht => h.exact_turn_nonneg ht
  epsOsc_tends := h.exact_components_tendsto.1
  epsRem_tends := h.exact_components_tendsto.2.1
  epsTurn_tends := h.exact_components_tendsto.2.2
  epsOsc_antitone := h.exact_osc_antitone
  epsRem_antitone := h.exact_rem_antitone
  epsTurn_antitone := h.exact_turn_antitone
  oscillatoryPrimitiveExists := h.oscillatoryPrimitiveExists
  oscillatoryPrimitiveBound := fun _ ht =>
    exactOscillatoryTail_bound h.oscillatoryLocallyIntegrable h.oscillatoryPrimitiveExists ht
  remIntegrable := h.remIntegrable
  remTailBound := fun _ _ => le_rfl
  turnIntegrable := h.turnIntegrable
  turnTail := fun _ _ => le_rfl
  multiplierEnvelope := h.multiplierEnvelope
  multiplierNonneg := h.multiplierNonneg
  multiplierIntegrable := h.multiplierIntegrable
  multiplierTail := h.multiplierTail

omit h in
/-- Exact same primitive and exact same raw Hamiltonian after tail substitution. -/
theorem exact_tail_identity (_h : UltravioletHypotheses d a cK) :
    d.toUV.P=d.P ∧ d.toUV.rawGenerator=d.coefficients.rawGenerator ∧
      d.toUV.rawFrame=d.coefficients.rawFrame ∧ d.toUV.epsUV=d.epsUV :=
  ⟨rfl,rfl,rfl,rfl⟩

end UltravioletHypotheses
end Inflation

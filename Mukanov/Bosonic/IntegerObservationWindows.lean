import Mukanov.Bosonic.IntegerObservation

/-! Whole-window sign certificates using fixed-denominator integer arithmetic. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mukanov.Bosonic.IntegerObservation
open Set

def Valid (w : ObservationWindow) : Prop :=
  let c := originalCellAt w.cell
  c.left ≤ w.time.lo ∧ w.time.lo ≤ w.time.hi ∧ w.time.hi ≤ c.right ∧
    observationErrorCheck c ∧ 0<(correlationRange c w.time).lo ∧
    match w.zone with
    | .before => w.time.hi ≤ originalRootOneLower ∧ 0<(responseRange c w.time).lo
    | .firstRoot => originalRootOneLower ≤ w.time.lo ∧ w.time.hi ≤ originalRootOneUpper
    | .between => originalRootOneUpper ≤ w.time.lo ∧ w.time.hi ≤ originalRootTwoLower ∧
        (responseRange c w.time).hi<0
    | .secondRoot => originalRootTwoLower ≤ w.time.lo ∧ w.time.hi ≤ originalRootTwoUpper
    | .after => originalRootTwoUpper ≤ w.time.lo ∧ 0<(responseRange c w.time).lo

instance (w : ObservationWindow) : Decidable (Valid w) := by
  unfold Valid
  cases w.zone <;> infer_instance

theorem window_sound (w : ObservationWindow) (hw : Valid w)
    {N : ℝ} (hN : w.time.Contains N) :
    0<finiteTurnXi originalFiniteTurn N ∧ w.zone.Holds N := by
  rcases hw with ⟨hl,_,hr,he,hxi,hzone⟩
  have hx := correlation_range_sound w.cell he w.time ⟨hl,hr⟩ hN
  refine ⟨IntegerInterval.lower_positive hxi hx,?_⟩
  have hs := response_range_sound w.cell he w.time ⟨hl,hr⟩ hN
  cases hz : w.zone with
  | before =>
    simp only [hz] at hzone
    change N ≤ (originalRootOneLower:ℝ) ∧ _
    exact ⟨hN.2.trans (by exact_mod_cast hzone.1),IntegerInterval.lower_positive hzone.2 hs⟩
  | firstRoot =>
    simp only [hz] at hzone
    change N ∈ Icc (originalRootOneLower:ℝ) (originalRootOneUpper:ℝ)
    exact ⟨(show (originalRootOneLower:ℝ) ≤ (w.time.lo:ℝ) from by exact_mod_cast hzone.1).trans hN.1,
      hN.2.trans (by exact_mod_cast hzone.2)⟩
  | between =>
    simp only [hz] at hzone
    change (originalRootOneUpper:ℝ) ≤ N ∧ N ≤ (originalRootTwoLower:ℝ) ∧ _
    exact ⟨(show (originalRootOneUpper:ℝ) ≤ (w.time.lo:ℝ) from by exact_mod_cast hzone.1).trans hN.1,
      hN.2.trans (by exact_mod_cast hzone.2.1),IntegerInterval.upper_negative hzone.2.2 hs⟩
  | secondRoot =>
    simp only [hz] at hzone
    change N ∈ Icc (originalRootTwoLower:ℝ) (originalRootTwoUpper:ℝ)
    exact ⟨(show (originalRootTwoLower:ℝ) ≤ (w.time.lo:ℝ) from by exact_mod_cast hzone.1).trans hN.1,
      hN.2.trans (by exact_mod_cast hzone.2)⟩
  | after =>
    simp only [hz] at hzone
    change (originalRootTwoUpper:ℝ) ≤ N ∧ _
    exact ⟨(show (originalRootTwoUpper:ℝ) ≤ (w.time.lo:ℝ) from by exact_mod_cast hzone.1).trans hN.1,
      IntegerInterval.lower_positive hzone.2 hs⟩

/-- Every point of the physical observation interval is covered. -/
theorem original_from_cover (ws : List ObservationWindow)
    (hc : ObservationChain (-3) 6 ws) (hv : ∀ w ∈ ws,Valid w) :
    ∀ N ∈ finiteTurnObservationInterval,
      0<finiteTurnXi originalFiniteTurn N ∧
      (finiteTurnResponseDet originalFiniteTurn N=0 ↔ N=observedRootOne ∨ N=observedRootTwo) ∧
      (finiteTurnResponseDet originalFiniteTurn N<0 ↔ observedRootOne<N ∧ N<observedRootTwo) := by
  intro N hN
  have hlo : ((-3:ℚ):ℝ)<N := by simpa using observation_interval_lower_bound hN
  have hhi : N ≤ ((6:ℚ):ℝ) := by simpa using hN.2
  obtain ⟨w,hw,hT⟩ := observation_chain_cover (-3) 6 ws hc hlo hhi
  have h := window_sound w (hv w hw) hT
  exact ⟨h.1,zone_exact_root_sign w.zone h.2⟩

end Mukanov.Bosonic.IntegerObservation

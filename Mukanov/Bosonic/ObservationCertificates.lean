import Mukanov.Bosonic.ObservationPolynomial

/-! Full-interval numerical certificate predicates for the original model. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mukanov.Bosonic
open Set

inductive ObservationZone where
  | before | firstRoot | between | secondRoot | after
  deriving DecidableEq, Repr

structure ObservationWindow where
  cell : Fin 618
  time : DyadicInterval
  zone : ObservationZone

def ObservationWindow.Valid (w : ObservationWindow) : Prop :=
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

instance (w : ObservationWindow) : Decidable w.Valid := by
  unfold ObservationWindow.Valid
  cases w.zone <;> infer_instance

def ObservationZone.Holds (z : ObservationZone) (N : ℝ) : Prop :=
  match z with
  | .before => N ≤ (originalRootOneLower:ℝ) ∧ 0<finiteTurnResponseDet originalFiniteTurn N
  | .firstRoot => N ∈ Icc (originalRootOneLower:ℝ) (originalRootOneUpper:ℝ)
  | .between => (originalRootOneUpper:ℝ) ≤ N ∧ N ≤ (originalRootTwoLower:ℝ) ∧
      finiteTurnResponseDet originalFiniteTurn N<0
  | .secondRoot => N ∈ Icc (originalRootTwoLower:ℝ) (originalRootTwoUpper:ℝ)
  | .after => (originalRootTwoUpper:ℝ) ≤ N ∧ 0<finiteTurnResponseDet originalFiniteTurn N

theorem observation_window_sound (w : ObservationWindow) (hw : w.Valid)
    {N : ℝ} (hN : w.time.Contains N) :
    0<finiteTurnXi originalFiniteTurn N ∧ w.zone.Holds N := by
  rcases hw with ⟨hl,_,hr,he,hxi,hzone⟩
  have hx := (correlation_range_sound w.cell he w.time ⟨hl,hr⟩ hN).1
  have hxp : (0:ℝ)<((correlationRange (originalCellAt w.cell) w.time).lo:ℝ) := by exact_mod_cast hxi
  refine ⟨hxp.trans_le hx,?_⟩
  have hs := response_range_sound w.cell he w.time ⟨hl,hr⟩ hN
  cases hz : w.zone with
  | before =>
    simp only [hz] at hzone
    change N ≤ (originalRootOneLower:ℝ) ∧ _
    exact ⟨hN.2.trans (by exact_mod_cast hzone.1),
      (show (0:ℝ)<((responseRange (originalCellAt w.cell) w.time).lo:ℝ) from by exact_mod_cast hzone.2).trans_le hs.1⟩
  | firstRoot =>
    simp only [hz] at hzone
    change N ∈ Icc (originalRootOneLower:ℝ) (originalRootOneUpper:ℝ)
    exact ⟨(show (originalRootOneLower:ℝ) ≤ (w.time.lo:ℝ) from by exact_mod_cast hzone.1).trans hN.1,
      hN.2.trans (by exact_mod_cast hzone.2)⟩
  | between =>
    simp only [hz] at hzone
    change (originalRootOneUpper:ℝ) ≤ N ∧ N ≤ (originalRootTwoLower:ℝ) ∧ _
    exact ⟨(show (originalRootOneUpper:ℝ) ≤ (w.time.lo:ℝ) from by exact_mod_cast hzone.1).trans hN.1,
      hN.2.trans (by exact_mod_cast hzone.2.1),
      hs.2.trans_lt (show ((responseRange (originalCellAt w.cell) w.time).hi:ℝ)<0 from by exact_mod_cast hzone.2.2)⟩
  | secondRoot =>
    simp only [hz] at hzone
    change N ∈ Icc (originalRootTwoLower:ℝ) (originalRootTwoUpper:ℝ)
    exact ⟨(show (originalRootTwoLower:ℝ) ≤ (w.time.lo:ℝ) from by exact_mod_cast hzone.1).trans hN.1,
      hN.2.trans (by exact_mod_cast hzone.2)⟩
  | after =>
    simp only [hz] at hzone
    change (originalRootTwoUpper:ℝ) ≤ N ∧ _
    exact ⟨(show (originalRootTwoUpper:ℝ) ≤ (w.time.lo:ℝ) from by exact_mod_cast hzone.1).trans hN.1,
      (show (0:ℝ)<((responseRange (originalCellAt w.cell) w.time).lo:ℝ) from by exact_mod_cast hzone.2).trans_le hs.1⟩

def ObservationChain (a b : ℚ) : List ObservationWindow → Prop
  | [] => a=b
  | w::ws => w.time.lo=a ∧ w.time.lo ≤ w.time.hi ∧ ObservationChain w.time.hi b ws

instance (a b : ℚ) (ws : List ObservationWindow) : Decidable (ObservationChain a b ws) := by
  induction ws generalizing a with
  | nil => unfold ObservationChain; infer_instance
  | cons w ws ih => unfold ObservationChain; haveI := ih w.time.hi; infer_instance

theorem observation_chain_append (a b c : ℚ) (xs ys : List ObservationWindow)
    (hx : ObservationChain a b xs) (hy : ObservationChain b c ys) : ObservationChain a c (xs++ys) := by
  induction xs generalizing a with
  | nil =>
    change a=b at hx
    simpa only [List.nil_append,hx] using hy
  | cons w xs ih => exact ⟨hx.1,hx.2.1,ih _ hx.2.2⟩

theorem observation_chain_cover (a b : ℚ) (ws : List ObservationWindow)
    (h : ObservationChain a b ws) {N : ℝ} (ha : (a:ℝ)<N) (hb : N ≤ (b:ℝ)) :
    ∃ w ∈ ws,w.time.Contains N := by
  induction ws generalizing a with
  | nil =>
    change a=b at h
    exact False.elim (not_lt_of_ge hb (by simpa only [h] using ha))
  | cons w ws ih =>
    rcases h with ⟨hl,_,hrest⟩
    by_cases hn : N ≤ (w.time.hi:ℝ)
    · exact ⟨w,by simp,⟨by simpa only [hl] using ha.le,hn⟩⟩
    · obtain ⟨v,hv,ht⟩ := ih w.time.hi hrest (lt_of_not_ge hn)
      exact ⟨v,by simp [hv],ht⟩

end Mukanov.Bosonic

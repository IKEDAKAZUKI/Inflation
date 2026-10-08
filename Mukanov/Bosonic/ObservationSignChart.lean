import Mukanov.Bosonic.ObservationCertificates
import Mukanov.Analysis.RootSigns

/-! The original two roots and all signs on the stated observation domain.
This module derives the logical consequence of a full interval cover. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mukanov.Bosonic
open Set

def observedRootOne : ℝ := Classical.choose original_root_one_bracket_unique.exists
def observedRootTwo : ℝ := Classical.choose original_root_two_bracket_unique.exists

theorem observed_root_one_spec : observedRootOne ∈ Icc (originalRootOneLower:ℝ) (originalRootOneUpper:ℝ) ∧
    finiteTurnResponseDet originalFiniteTurn observedRootOne=0 := Classical.choose_spec original_root_one_bracket_unique.exists

theorem observed_root_two_spec : observedRootTwo ∈ Icc (originalRootTwoLower:ℝ) (originalRootTwoUpper:ℝ) ∧
    finiteTurnResponseDet originalFiniteTurn observedRootTwo=0 := Classical.choose_spec original_root_two_bracket_unique.exists

theorem observed_roots_interior :
    (originalRootOneLower:ℝ)<observedRootOne ∧ observedRootOne<(originalRootOneUpper:ℝ) ∧
      (originalRootTwoLower:ℝ)<observedRootTwo ∧ observedRootTwo<(originalRootTwoUpper:ℝ) := by
  have h1 := observed_root_one_spec
  have h2 := observed_root_two_spec
  refine ⟨?_,?_,?_,?_⟩
  · by_contra h
    have he : observedRootOne=(originalRootOneLower:ℝ) := le_antisymm (not_lt.mp h) h1.1.1
    have hz := h1.2
    rw [he] at hz
    linarith [original_root_one_endpoint_signs.1]
  · by_contra h
    have he : observedRootOne=(originalRootOneUpper:ℝ) := le_antisymm h1.1.2 (not_lt.mp h)
    have hz := h1.2
    rw [he] at hz
    linarith [original_root_one_endpoint_signs.2]
  · by_contra h
    have he : observedRootTwo=(originalRootTwoLower:ℝ) := le_antisymm (not_lt.mp h) h2.1.1
    have hz := h2.2
    rw [he] at hz
    linarith [original_root_two_endpoint_signs.1]
  · by_contra h
    have he : observedRootTwo=(originalRootTwoUpper:ℝ) := le_antisymm h2.1.2 (not_lt.mp h)
    have hz := h2.2
    rw [he] at hz
    linarith [original_root_two_endpoint_signs.2]

theorem observed_root_order : observedRootOne<observedRootTwo := by
  have hs : (originalRootOneUpper:ℝ)<(originalRootTwoLower:ℝ) := by norm_num [originalRootOneUpper,originalRootTwoLower]
  exact observed_root_one_spec.1.2.trans_lt (hs.trans_le observed_root_two_spec.1.1)

theorem first_root_local_sign {N : ℝ}
    (hN : N ∈ Icc (originalRootOneLower:ℝ) (originalRootOneUpper:ℝ)) :
    (finiteTurnResponseDet originalFiniteTurn N=0 ↔ N=observedRootOne) ∧
      (finiteTurnResponseDet originalFiniteTurn N<0 ↔ observedRootOne<N) := by
  apply strict_anti_root_sign _ observed_root_one_spec.1 observed_root_one_spec.2 hN
  exact strictAntiOn_of_deriv_neg (convex_Icc _ _) (finite_turn_response_continuous _).continuousOn
    (fun x hx => original_root_one_derivative_negative (interior_subset hx))

theorem second_root_local_sign {N : ℝ}
    (hN : N ∈ Icc (originalRootTwoLower:ℝ) (originalRootTwoUpper:ℝ)) :
    (finiteTurnResponseDet originalFiniteTurn N=0 ↔ N=observedRootTwo) ∧
      (finiteTurnResponseDet originalFiniteTurn N<0 ↔ N<observedRootTwo) := by
  apply strict_mono_root_sign _ observed_root_two_spec.1 observed_root_two_spec.2 hN
  exact strictMonoOn_of_deriv_pos (convex_Icc _ _) (finite_turn_response_continuous _).continuousOn
    (fun x hx => original_root_two_derivative_positive (interior_subset hx))

theorem zone_exact_root_sign (z : ObservationZone) {N : ℝ} (hz : z.Holds N) :
    (finiteTurnResponseDet originalFiniteTurn N=0 ↔ N=observedRootOne ∨ N=observedRootTwo) ∧
      (finiteTurnResponseDet originalFiniteTurn N<0 ↔ observedRootOne<N ∧ N<observedRootTwo) := by
  have h1 := observed_roots_interior
  have hs : (originalRootOneUpper:ℝ)<(originalRootTwoLower:ℝ) := by norm_num [originalRootOneUpper,originalRootTwoLower]
  have horder := observed_root_order
  constructor
  · constructor
    · intro hzero
      cases z with
      | before => exact False.elim (ne_of_gt hz.2 hzero)
      | after => exact False.elim (ne_of_gt hz.2 hzero)
      | between => exact False.elim (ne_of_lt hz.2.2 hzero)
      | firstRoot => exact Or.inl ((first_root_local_sign hz).1.mp hzero)
      | secondRoot => exact Or.inr ((second_root_local_sign hz).1.mp hzero)
    · rintro (rfl|rfl)
      · exact observed_root_one_spec.2
      · exact observed_root_two_spec.2
  · cases z with
    | before =>
      change N ≤ (originalRootOneLower:ℝ) ∧ _ at hz
      constructor <;> intro h <;> exfalso <;> linarith [hz.1,hz.2,h1.1]
    | after =>
      change (originalRootTwoUpper:ℝ) ≤ N ∧ _ at hz
      constructor <;> intro h <;> exfalso <;> linarith [hz.1,hz.2,h1.2.2.2]
    | between =>
      change (originalRootOneUpper:ℝ) ≤ N ∧ N ≤ (originalRootTwoLower:ℝ) ∧ _ at hz
      constructor
      · intro _
        exact ⟨h1.2.1.trans_le hz.1,hz.2.1.trans_lt h1.2.2.1⟩
      · intro _
        exact hz.2.2
    | firstRoot =>
      have he := (first_root_local_sign hz).2
      have hr : N<observedRootTwo := hz.2.trans_lt (hs.trans h1.2.2.1)
      exact ⟨fun h => ⟨he.mp h,hr⟩,fun h => he.mpr h.1⟩
    | secondRoot =>
      have he := (second_root_local_sign hz).2
      have hl : observedRootOne<N := h1.2.1.trans (hs.trans_le hz.1)
      exact ⟨fun h => ⟨hl,he.mp h⟩,fun h => he.mpr h.2⟩

theorem original_observation_from_cover (ws : List ObservationWindow)
    (hc : ObservationChain (-3) 6 ws) (hv : ∀ w ∈ ws,w.Valid) :
    ∀ N ∈ finiteTurnObservationInterval,
      0<finiteTurnXi originalFiniteTurn N ∧
      (finiteTurnResponseDet originalFiniteTurn N=0 ↔ N=observedRootOne ∨ N=observedRootTwo) ∧
      (finiteTurnResponseDet originalFiniteTurn N<0 ↔ observedRootOne<N ∧ N<observedRootTwo) := by
  intro N hN
  have hlo : ((-3:ℚ):ℝ)<N := by simpa using observation_interval_lower_bound hN
  have hhi : N ≤ ((6:ℚ):ℝ) := by simpa using hN.2
  obtain ⟨w,hw,hT⟩ := observation_chain_cover (-3) 6 ws hc hlo hhi
  have h := observation_window_sound w (hv w hw) hT
  exact ⟨h.1,zone_exact_root_sign w.zone h.2⟩

end Mukanov.Bosonic

import Mukanov.Bosonic.OriginalObservationCover
import Mukanov.Bosonic.FinalNegativityRounding
import Mukanov.Bosonic.EarlyTransientRegression

/-! The original finite-turn separation on its exact observation domain.
All numerical premises are discharged by kernel-checked finite certificates. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mukanov.Bosonic
open Set FockTraceClass

theorem original_observation_Xi_positive :
    ∀ N ∈ finiteTurnObservationInterval,0<finiteTurnXi originalFiniteTurn N :=
  fun N hN => (original_observation_full_certificate N hN).1

theorem original_observation_Xi_nonnegative :
    ∀ N ∈ finiteTurnObservationInterval,0 ≤ finiteTurnXi originalFiniteTurn N :=
  fun N hN => (original_observation_Xi_positive N hN).le

theorem original_observation_purity_derivative_negative {N : ℝ}
    (hN : N ∈ finiteTurnObservationInterval) :
    deriv (finiteTurnOperatorPurity originalFiniteTurn) N<0 := by
  rw [(finite_turn_operator_purity_factored_derivative originalFiniteTurn N).deriv]
  have hr := original_finite_turn_profile_pos N
  have hx := original_observation_Xi_positive N hN
  have hd := Real.sqrt_pos.mpr (finite_turn_curvature_determinant_positive originalFiniteTurn N)
  apply div_neg_of_neg_of_pos
  · nlinarith [mul_pos hr hx]
  · positivity

theorem original_observation_purity_strict_antitone :
    StrictAntiOn (finiteTurnOperatorPurity originalFiniteTurn) finiteTurnObservationInterval :=
  strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun N _ => (finite_turn_operator_purity_factored_derivative originalFiniteTurn N).continuousAt.continuousWithinAt)
    (fun N hN => original_observation_purity_derivative_negative (interior_subset hN))

theorem original_observation_purity_antitone :
    AntitoneOn (finiteTurnOperatorPurity originalFiniteTurn) finiteTurnObservationInterval :=
  original_observation_purity_strict_antitone.antitoneOn

theorem original_observation_root_exclusion :
    ∀ N ∈ finiteTurnObservationInterval,
      finiteTurnResponseDet originalFiniteTurn N=0 ↔ N=observedRootOne ∨ N=observedRootTwo :=
  fun N hN => (original_observation_full_certificate N hN).2.1

theorem original_observation_negative_region :
    ∀ N ∈ finiteTurnObservationInterval,
      finiteTurnResponseDet originalFiniteTurn N<0 ↔ observedRootOne<N ∧ N<observedRootTwo :=
  fun N hN => (original_observation_full_certificate N hN).2.2

theorem original_observation_roots_in_domain :
    observedRootOne ∈ finiteTurnObservationInterval ∧ observedRootTwo ∈ finiteTurnObservationInterval := by
  have ht := (original_preparation_time_enclosure 20 (by norm_num) _ original_replacement_time_checked).2
  have hq : originalReplacementTimeInterval.hi ≤ originalRootOneLower := by decide +kernel
  have hlo := ht.trans ((Rat.cast_le (K := ℝ)).mpr hq)
  have hhi : (originalRootTwoUpper:ℝ) ≤ 6 := by norm_num [originalRootTwoUpper]
  have ha := hlo.trans observed_root_one_spec.1.1
  have hb := observed_root_two_spec.1.2.trans hhi
  exact ⟨⟨ha,observed_root_order.le.trans hb⟩,⟨ha.trans observed_root_order.le,hb⟩⟩

theorem original_observation_positive_region :
    ∀ N ∈ finiteTurnObservationInterval,
      0<finiteTurnResponseDet originalFiniteTurn N ↔ N<observedRootOne ∨ observedRootTwo<N := by
  intro N hN
  have hz := original_observation_root_exclusion N hN
  have hn := original_observation_negative_region N hN
  constructor
  · intro hp
    by_cases hl : N<observedRootOne
    · exact Or.inl hl
    by_cases hr : observedRootTwo<N
    · exact Or.inr hr
    have hne1 : N ≠ observedRootOne := fun he => (ne_of_gt hp) (hz.mpr (Or.inl he))
    have hne2 : N ≠ observedRootTwo := fun he => (ne_of_gt hp) (hz.mpr (Or.inr he))
    have hneg := hn.mpr ⟨lt_of_le_of_ne (le_of_not_gt hl) hne1.symm,
      lt_of_le_of_ne (le_of_not_gt hr) hne2⟩
    linarith
  · intro h
    have hnot : ¬finiteTurnResponseDet originalFiniteTurn N<0 := by
      intro ht
      have hb := hn.mp ht
      rcases h with hl|hr <;> linarith
    have hne : finiteTurnResponseDet originalFiniteTurn N ≠ 0 := by
      intro ht
      rcases hz.mp ht with he|he <;> rcases h with hl|hr <;> subst N <;> linarith [observed_root_order]
    exact lt_of_le_of_ne (le_of_not_gt hnot) hne.symm

/-- Both zero endpoints and every intervening real time are EB. -/
theorem original_observation_EB_between_roots :
    ∀ N ∈ Icc observedRootOne observedRootTwo,
      (finiteTurnReplacementChannel originalFiniteTurn (finiteTurnAtEfold originalFiniteTurn N)).IsEntanglementBreaking := by
  intro N hN
  have hobs : N ∈ finiteTurnObservationInterval :=
    ⟨original_observation_roots_in_domain.1.1.trans hN.1,hN.2.trans original_observation_roots_in_domain.2.2⟩
  apply finite_turn_original_nonpositive_response_eb originalFiniteTurn (finiteTurnAtEfold originalFiniteTurn N)
  change finiteTurnResponseDet originalFiniteTurn N ≤ 0
  by_cases h1 : N=observedRootOne
  · rw [h1,observed_root_one_spec.2]
  by_cases h2 : N=observedRootTwo
  · rw [h2,observed_root_two_spec.2]
  exact ((original_observation_negative_region N hobs).mpr
    ⟨lt_of_le_of_ne hN.1 (Ne.symm h1),lt_of_le_of_ne hN.2 h2⟩).le

theorem original_observation_finite_source_zero_between_roots (n : ℝ) (hn : 0<n) :
    ∀ N ∈ Icc observedRootOne observedRootTwo,
      Real.log ‖(finiteTurnReplacementChannel originalFiniteTurn (finiteTurnAtEfold originalFiniteTurn N)).sourceTMSVOutputPT n hn‖=0 :=
  fun N hN => FockChannel.eb_source_tmsv_log_zero _ (original_observation_EB_between_roots N hN) n hn

theorem original_observation_not_CP_divisible :
    ¬ FockChannel.IsCPDivisibleOn finiteTurnObservationInterval
      (fun N => finiteTurnReplacementChannel originalFiniteTurn (finiteTurnAtEfold originalFiniteTurn N)) := by
  have ha : (originalRootOneUpper:ℝ) ∈ finiteTurnObservationInterval := original_certified_recovery_chronology
  have hb : (6:ℝ) ∈ finiteTurnObservationInterval := ⟨ha.1.trans ha.2,le_rfl⟩
  exact FockChannel.eb_revival_not_cpDivisibleOn _ ha hb ha.2
    original_earlier_replacement_EB original_final_replacement_not_EB

/-- The complete original finite-turn benchmark on [N_Lambda,6], retaining
xi=250, the same retained entropy marginal, and the fixed n=1/5 source. -/
theorem original_finite_turn_observation_separation :
    ∃ N1 N2 : ℝ,
      N1 ∈ Icc (originalRootOneLower:ℝ) (originalRootOneUpper:ℝ) ∧
      N2 ∈ Icc (originalRootTwoLower:ℝ) (originalRootTwoUpper:ℝ) ∧ N1<N2 ∧
      (∀ N ∈ finiteTurnObservationInterval,
        finiteTurnResponseDet originalFiniteTurn N=0 ↔ N=N1 ∨ N=N2) ∧
      (∀ N ∈ finiteTurnObservationInterval,
        finiteTurnResponseDet originalFiniteTurn N<0 ↔ N1<N ∧ N<N2) ∧
      (∀ N ∈ finiteTurnObservationInterval,
        0<finiteTurnResponseDet originalFiniteTurn N ↔ N<N1 ∨ N2<N) ∧
      (∀ N ∈ Icc N1 N2,
        (finiteTurnReplacementChannel originalFiniteTurn (finiteTurnAtEfold originalFiniteTurn N)).IsEntanglementBreaking) ∧
      AntitoneOn (finiteTurnOperatorPurity originalFiniteTurn) finiteTurnObservationInterval ∧
      ((13/200:ℝ)<Real.log ‖(finiteTurnReplacementChannel originalFiniteTurn
        (finiteTurnAtEfold originalFiniteTurn 6)).sourceTMSVOutputPT (1/5) (by norm_num)‖ ∧
        Real.log ‖(finiteTurnReplacementChannel originalFiniteTurn
        (finiteTurnAtEfold originalFiniteTurn 6)).sourceTMSVOutputPT (1/5) (by norm_num)‖<(3/40:ℝ)) ∧
      ((799/2000:ℝ)<finiteTurnOperatorPurity originalFiniteTurn 6 ∧
        finiteTurnOperatorPurity originalFiniteTurn 6<(801/2000:ℝ)) ∧
      ¬ FockChannel.IsCPDivisibleOn finiteTurnObservationInterval
        (fun N => finiteTurnReplacementChannel originalFiniteTurn (finiteTurnAtEfold originalFiniteTurn N)) :=
  ⟨observedRootOne,observedRootTwo,observed_root_one_spec.1,observed_root_two_spec.1,
    observed_root_order,original_observation_root_exclusion,original_observation_negative_region,
    original_observation_positive_region,original_observation_EB_between_roots,
    original_observation_purity_antitone,original_final_negativity_rounding,
    original_final_operator_purity_enclosure,original_observation_not_CP_divisible⟩

/-- Observation monotonicity and the earlier transient refer to one unchanged state trajectory. -/
theorem original_purity_domain_separation :
    AntitoneOn (finiteTurnOperatorPurity originalFiniteTurn)
      (Icc (finiteN originalFiniteTurn.epsilon 20) 6) ∧
    ¬ AntitoneOn (finiteTurnOperatorPurity originalFiniteTurn)
      (Icc (finiteN originalFiniteTurn.epsilon 250) 6) :=
  ⟨original_observation_purity_antitone,original_not_antitone_from_initial⟩

end Mukanov.Bosonic

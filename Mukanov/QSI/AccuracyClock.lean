import Mukanov.QSI.SlowBound
import Mathlib.Data.ENNReal.Real

namespace Mukanov
open Set

/-- Suffix condition on the upper certificate U, not on the optimized true
Wasserstein error. This distinction is part of the manuscript's definition. -/
def qsiUpperSuffix (U : ℝ → ℝ) (M eta N : ℝ) : Prop :=
  N ∈ Icc 0 M ∧ ∀ t ∈ Icc N M, U t ≤ eta

/-- The certified clock is an extended nonnegative real. Its empty admissible
set has infimum +infinity, exactly as in the source. -/
noncomputable def qsiCertifiedAccuracyTime (U : ℝ → ℝ) (M eta : ℝ) : ENNReal :=
  sInf (ENNReal.ofReal '' {N : ℝ | qsiUpperSuffix U M eta N})

/-- Equivalence with the manuscript supremum, under its finite-window
boundedness condition. No redefinition of the certified clock is hidden here. -/
theorem qsiUpperSuffix_iff_sup {U : ℝ → ℝ} {M eta N : ℝ}
    (hNM : N ∈ Icc 0 M) (hb : BddAbove (U '' Icc N M)) :
    qsiUpperSuffix U M eta N ↔ sSup (U '' Icc N M) ≤ eta := by
  have hn : (U '' Icc N M).Nonempty := ⟨U N, ⟨N, ⟨le_rfl,hNM.2⟩,rfl⟩⟩
  constructor
  · intro h
    apply csSup_le hn
    rintro z ⟨t,ht,rfl⟩
    exact h.2 t ht
  · intro h
    refine ⟨hNM, ?_⟩
    intro t ht
    exact (le_csSup hb ⟨t,ht,rfl⟩).trans h

theorem qsiCertifiedAccuracyTime_le {U : ℝ → ℝ} {M eta N : ℝ}
    (hN : qsiUpperSuffix U M eta N) :
    qsiCertifiedAccuracyTime U M eta ≤ ENNReal.ofReal N :=
  sInf_le ⟨N,hN,rfl⟩

theorem qsiCertifiedAccuracyTime_empty {U : ℝ → ℝ} {M eta : ℝ}
    (h : ∀ N, ¬ qsiUpperSuffix U M eta N) :
    qsiCertifiedAccuracyTime U M eta = ⊤ := by
  have he : {N : ℝ | qsiUpperSuffix U M eta N} = ∅ := by
    ext N
    simp [h N]
  simp [qsiCertifiedAccuracyTime, he]

/-- A lower witness to genuine error excludes earlier upper-certified suffixes
only after the genuine-error-to-upper-bound inequality has been supplied. -/
theorem qsiCertifiedAccuracyTime_ge_of_true_failure
    {U Dtrue : ℝ → ℝ} {M eta t : ℝ}
    (htM : t ≤ M) (hDU : Dtrue t ≤ U t) (hfail : eta < Dtrue t) :
    ENNReal.ofReal t ≤ qsiCertifiedAccuracyTime U M eta := by
  apply le_sInf
  rintro z ⟨N,hN,rfl⟩
  apply ENNReal.ofReal_le_ofReal
  by_contra hn
  have hNt : N ≤ t := (lt_of_not_ge hn).le
  exact (not_lt_of_ge (hN.2 t ⟨hNt,htM⟩)) (hfail.trans_le hDU)

/-- Monotonicity of the certified clock with respect to a pointwise increase
of the upper bound. -/
theorem qsiCertifiedAccuracyTime_mono {U V : ℝ → ℝ} {M eta : ℝ}
    (hUV : ∀ t ∈ Icc 0 M, U t ≤ V t) :
    qsiCertifiedAccuracyTime U M eta ≤ qsiCertifiedAccuracyTime V M eta := by
  apply le_sInf
  rintro z ⟨N,hN,rfl⟩
  apply qsiCertifiedAccuracyTime_le
  refine ⟨hN.1, ?_⟩
  intro t ht
  exact (hUV t ⟨hN.1.1.trans ht.1,ht.2⟩).trans (hN.2 t ht)

/-- The slow single-exponential upper bound is nonnegative at physical times. -/
theorem slowUpperSq_nonneg {lam a b t : ℝ} (hlam : lam < 0)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) : 0 ≤ slowUpperSq lam a b t := by
  have he0 := (Real.exp_pos (2*lam*t)).le
  have he1 : Real.exp (2*lam*t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h1 := mul_nonneg ha he0
  have h2 := mul_nonneg hb (sub_nonneg.mpr he1)
  unfold slowUpperSq
  nlinarith

/-- The source continuous-time slow bound as a real nonnegative function. -/
noncomputable def qsiSlowUpper (lam a b t : ℝ) : ℝ :=
  Real.sqrt (slowUpperSq lam a b t)

theorem qsiSlowUpper_continuous (lam a b : ℝ) : Continuous (qsiSlowUpper lam a b) := by
  unfold qsiSlowUpper slowUpperSq
  fun_prop

/-- Endpoint certification controls every point of the full continuous-time
window, including its two endpoints. -/
theorem qsiSlowUpper_suffix_of_endpoints {lam a b N M eta : ℝ}
    (hlam : lam < 0) (hN : N ∈ Icc 0 M) (he : 0 ≤ eta)
    (hleft : slowUpperSq lam a b N ≤ eta^2)
    (hright : slowUpperSq lam a b M ≤ eta^2) :
    qsiUpperSuffix (qsiSlowUpper lam a b) M eta N := by
  refine ⟨hN, ?_⟩
  intro t ht
  have hsq := (slowUpperSq_le_endpointMax hlam hN.2 ht.1 ht.2).trans
    (max_le hleft hright)
  have hs := Real.sqrt_le_sqrt hsq
  simpa [qsiSlowUpper, Real.sqrt_sq he] using hs

/-- The supremum formulation applies to the actual continuous slow upper. -/
theorem qsiSlowUpper_suffix_iff_sup {lam a b M eta N : ℝ} (hN : N ∈ Icc 0 M) :
    qsiUpperSuffix (qsiSlowUpper lam a b) M eta N ↔
      sSup (qsiSlowUpper lam a b '' Icc N M) ≤ eta := by
  apply qsiUpperSuffix_iff_sup hN
  exact isCompact_Icc.bddAbove_image (qsiSlowUpper_continuous lam a b).continuousOn

/-- Upper witness regions are open using only finite-time continuity. -/
theorem qsi_fixed_forward_region_open {P : Type*} [TopologicalSpace P]
    {upper witness etaSq : P → ℝ} (hu : Continuous upper)
    (hw : Continuous witness) (he : Continuous etaSq) :
    IsOpen {p | upper p < etaSq p ∧ 0 < witness p} :=
  (isOpen_lt hu he).inter (isOpen_lt continuous_const hw)

theorem qsi_fixed_reverse_region_open {P : Type*} [TopologicalSpace P]
    {lower witness etaSq : P → ℝ} (hl : Continuous lower)
    (hw : Continuous witness) (he : Continuous etaSq) :
    IsOpen {p | witness p < 0 ∧ etaSq p < lower p} :=
  (isOpen_lt hw continuous_const).inter (isOpen_lt he hl)

end Mukanov


namespace Mukanov
open Set

/-- Failure at the right endpoint makes the admissible set empty. -/
theorem qsiCertifiedAccuracyTime_terminal_failure {U : ℝ → ℝ} {M eta : ℝ}
    (hbad : eta < U M) : qsiCertifiedAccuracyTime U M eta = ⊤ := by
  apply qsiCertifiedAccuracyTime_empty
  intro N hN
  exact (not_lt_of_ge (hN.2 M ⟨hN.1.2,le_rfl⟩)) hbad

/-- Both endpoints within tolerance give the exact zero clock. -/
theorem qsiSlowClock_zero {lam a b M eta : ℝ}
    (hlam : lam < 0) (hM : 0 ≤ M) (he : 0 ≤ eta)
    (h0 : slowUpperSq lam a b 0 ≤ eta^2)
    (hMbound : slowUpperSq lam a b M ≤ eta^2) :
    qsiCertifiedAccuracyTime (qsiSlowUpper lam a b) M eta = 0 := by
  have h := qsiCertifiedAccuracyTime_le
    (qsiSlowUpper_suffix_of_endpoints hlam ⟨le_rfl,hM⟩ he h0 hMbound)
  apply le_antisymm
  · simpa using h
  · exact zero_le

theorem slowUpperSq_strictAnti {lam a b : ℝ} (hlam : lam < 0) (hba : b < a) :
    StrictAnti (slowUpperSq lam a b) := by
  intro t u htu
  have he : Real.exp (2*lam*u) < Real.exp (2*lam*t) :=
    Real.exp_lt_exp.mpr (by nlinarith)
  have hp := mul_lt_mul_of_pos_left he (sub_pos.mpr hba)
  unfold slowUpperSq
  linarith

/-- The source interior crossing lies strictly after zero. -/
theorem slowAccuracyTime_pos {lam a b eta : ℝ} (hlam : lam < 0)
    (hb : b < eta^2) (ha : eta^2 < a) :
    0 < slowAccuracyTime lam a b eta := by
  have hab : 0 < a-b := by linarith
  have hr : 0 < (eta^2-b)/(a-b) := div_pos (sub_pos.mpr hb) hab
  have hr1 : (eta^2-b)/(a-b) < 1 := (div_lt_one hab).mpr (by linarith)
  exact div_pos_of_neg_of_neg (Real.log_neg hr hr1) (by nlinarith)

/-- The logarithmic crossing formula equals the *infimum-defined* source
clock, not merely a substitution into the scalar exponential. -/
theorem qsiSlowClock_interior {lam a b M eta : ℝ} (hlam : lam < 0)
    (he : 0 ≤ eta) (hb : b < eta^2) (ha : eta^2 < a)
    (hCM : slowAccuracyTime lam a b eta ≤ M) :
    qsiCertifiedAccuracyTime (qsiSlowUpper lam a b) M eta =
      ENNReal.ofReal (slowAccuracyTime lam a b eta) := by
  let C := slowAccuracyTime lam a b eta
  have hC : 0 < C := slowAccuracyTime_pos hlam hb ha
  have hab : b < a := hb.trans ha
  have hc : slowUpperSq lam a b C = eta^2 :=
    slowAccuracyTime_hits_tolerance hlam.ne hab.ne'
      (div_pos (sub_pos.mpr hb) (sub_pos.mpr hab))
  have hmono := slowUpperSq_strictAnti hlam hab
  apply le_antisymm
  · apply qsiCertifiedAccuracyTime_le
    apply qsiSlowUpper_suffix_of_endpoints hlam ⟨hC.le,hCM⟩ he hc.le
    exact (hmono.antitone hCM).trans hc.le
  · apply le_sInf
    rintro z ⟨N,hN,rfl⟩
    apply ENNReal.ofReal_le_ofReal
    by_contra hnot
    have hNC : N < C := lt_of_not_ge hnot
    have hhigh : eta^2 < slowUpperSq lam a b N := by
      rw [← hc]
      exact hmono hNC
    have hu := hN.2 N ⟨le_rfl,hN.1.2⟩
    have hsq := Real.sq_sqrt (show 0 ≤ slowUpperSq lam a b N from (sq_nonneg eta).trans hhigh.le)
    have hroot := Real.sqrt_nonneg (slowUpperSq lam a b N)
    unfold qsiSlowUpper at hu
    nlinarith

end Mukanov

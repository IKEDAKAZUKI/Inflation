import Inflation.Ultraviolet.RetainedEnvironmentPeriodicity
import Inflation.Ultraviolet.ResponseTailEstimate
import Inflation.Modulation.BDCovarianceRate

/-!
# Retained-environment rates for the Mukhanov–Sasaki flow

The same normalized physical matrix supplies the joint pure BD covariance,
its entropy marginal, and the response at the two preparation scales.
The marginal eigenvalue error is inverse-square, while the full invariant
period difference is inverse-linear.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Modulation
open Filter Topology Set MeasureTheory
open scoped Matrix.Norms.L2Operator

/-- Environmental vacuum excess and one-period drift on a common UV tail. -/
theorem physical_retained_environment_inverse_square (r m : ℝ) (hr : r ≠ 0)
    (W : ℝ → Mat4) (hW : NormalizedPhysicalFlow r m W) :
    ∃ K b : ℝ, 0 ≤ K ∧ 0 < b ∧ ∀ t ≥ b,
      (0 ≤ retainedEnvironmentEigenvalue W t - 1 / 2 ∧
        retainedEnvironmentEigenvalue W t - 1 / 2 ≤ K ^ 2 / t ^ 2) ∧
      retainedEnvironmentPeriodError W r t ≤ K ^ 2 / t ^ 2 := by
  obtain ⟨K, b, hK, hb, hcov⟩ := physical_bd_covariance_rate r m hr W hW
  refine ⟨K, b, hK, hb, ?_⟩
  intro t ht
  have ht0 : 0 < t := hb.trans_le ht
  have hts := periodShift_ge hr ht0.le
  have hs0 : 0 < periodShift r t := ht0.trans_le hts
  have h1 := retainedEnvironmentEigenvalue_inverse_square W
    (hW.2.2.1 t ht0) ht0 hK (hcov t ht)
  have h2 := retainedEnvironmentEigenvalue_inverse_square W
    (hW.2.2.1 _ hs0) hs0 hK (hcov _ (ht.trans hts))
  have hden : K ^ 2 / (periodShift r t) ^ 2 ≤ K ^ 2 / t ^ 2 :=
    div_le_div_of_nonneg_left (sq_nonneg K) (sq_pos_of_pos ht0)
      (pow_le_pow_left₀ ht0.le hts 2)
  refine ⟨h1, ?_⟩
  unfold retainedEnvironmentPeriodError
  apply abs_le.mpr
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2.trans hden]

/-- An inverse-linear response-period estimate for every normalized physical flow. -/
theorem physical_response_period_rate (r m : ℝ) (hr : r ≠ 0)
    (W : ℝ → Mat4) (hW : NormalizedPhysicalFlow r m W) (x : ℝ) :
    ∃ C b : ℝ, 0 ≤ C ∧ 0 < b ∧ ∀ t ≥ b,
      |flowResponse W x (periodShift r t) - flowResponse W x t| ≤ C / t := by
  obtain ⟨C, b, hC, hb, hbound⟩ := physical_uv_inverse_rate r m hr W hW
  let d := physicalUVData r m
  let F := physicalDressedFlow r m W
  have hUV : UVHypotheses d 1 (msMultiplierConstant r (physicalMassSq r m) 1) :=
    msUV_hypotheses hr (by norm_num) (by norm_num)
  have hrestore (u : ℝ) : W u = restoredFundamental d.rawFrame F u := by
    dsimp [restoredFundamental, F, physicalDressedFlow, d]
    rw [← mul_assoc, paperSymplectic_mul_inv (uv_rawFrame_symplectic _ _), one_mul]
  refine ⟨8 * C * ‖W x‖ ^ 2, max b (max C 1), by positivity,
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1)
      ((le_max_right C 1).trans (le_max_right _ _)), ?_⟩
  intro t ht
  have htb : b ≤ t := (le_max_left _ _).trans ht
  have ht1 : 1 ≤ t := (le_max_right C 1).trans ((le_max_right _ _).trans ht)
  have htC : C ≤ t := (le_max_left C 1).trans ((le_max_right _ _).trans ht)
  have ht0 : 0 < t := hb.trans_le htb
  have hts := periodShift_ge hr ht0.le
  have htF : ‖(F t)⁻¹ - 1‖ ≤ C / t := (hbound t htb).2
  have hsF : ‖(F (periodShift r t))⁻¹ - 1‖ ≤ C / t :=
    ((hbound _ (htb.trans hts)).2).trans (div_le_div_of_nonneg_left hC ht0 hts)
  have hsmall : C / t ≤ 1 := (div_le_one ht0).mpr htC
  have h := response_period_error_of_inverse_bounds hUV W F x ht1
    (hrestore t) (hrestore (periodShift r t)) htF hsF
    (htF.trans hsmall) (hsF.trans hsmall)
  have he : d.epsTurn t = 0 := rfl
  change |flowResponse W x (periodShift r t) - flowResponse W x t| ≤ _ at h
  rw [he] at h
  calc
    _ ≤ 4 * ‖W x‖ ^ 2 * (C / t + C / t + 0 / 2) := h
    _ = _ := by ring

/-- The retained-environment period error is O(1/t), with environmental drift O(1/t²). -/
theorem physical_retained_environment_period_rate (r m : ℝ) (hr : r ≠ 0)
    (W : ℝ → Mat4) (hW : NormalizedPhysicalFlow r m W) (x : ℝ) (hx : 0 < x) :
    ∃ C b : ℝ, 0 ≤ C ∧ 0 < b ∧ x ≤ b ∧ ∀ t ≥ b,
      |flowResponse W x (periodShift r t) - flowResponse W x t| +
        |retainedFlowNoiseAmplitude W x (periodShift r t) -
          retainedFlowNoiseAmplitude W x t| ≤ C / t := by
  obtain ⟨K, bE, _hK, _hbE, hE⟩ := physical_retained_environment_inverse_square r m hr W hW
  obtain ⟨C, bR, hC, hbR, hR⟩ := physical_response_period_rate r m hr W hW x
  have hnu := (retainedEnvironmentEigenvalue_tendsto (physicalUVData r m) W
    hW.2.2.1 hW.2.2.2).comp (periodShift_tendsto hr)
  have hnuBound : ∀ᶠ t in atTop, retainedEnvironmentEigenvalue W (periodShift r t) < 2 :=
    hnu.eventually (gt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 2))
  have hresp := normalized_response_eventually_bounded (physicalUVData r m) W hW.2.2.1 hW.2.2.2
  let D := 3 * C + (1 + 4 * ‖W x‖ ^ 2)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hevent : ∀ᶠ t in atTop,
      |flowResponse W x (periodShift r t) - flowResponse W x t| +
        |retainedFlowNoiseAmplitude W x (periodShift r t) -
          retainedFlowNoiseAmplitude W x t| ≤ (D * (1 + K ^ 2)) / t := by
    filter_upwards [hnuBound, hresp, eventually_ge_atTop bE,
      eventually_ge_atTop bR, eventually_ge_atTop (1 : ℝ)] with t hnuS hrt htE htR ht1
    have ht0 : 0 < t := hbR.trans_le htR
    have hs0 : 0 < periodShift r t := ht0.trans_le (periodShift_ge hr ht0.le)
    have hresponse : |flowResponse W x (periodShift r t) - flowResponse W x t| ≤ C * (1 / t) := by
      simpa only [mul_one_div] using hR t htR
    have hmain := retained_environment_periodic_bound (hW.2.2.1 x hx)
      (hW.2.2.1 _ hs0) (hW.2.2.1 t ht0) (hrt x) hnuS.le hC
      (div_nonneg (by norm_num) ht0.le) hresponse
    norm_num only [show (1 : ℝ) + 2 = 3 by norm_num] at hmain
    have hEnv : retainedEnvironmentPeriodError W r t ≤ K ^ 2 / t := by
      apply ((hE t htE).2).trans
      exact div_le_div_of_nonneg_left (sq_nonneg K) ht0 (by nlinarith)
    have hsum : 1 / t + retainedEnvironmentPeriodError W r t ≤ (1 + K ^ 2) / t := by
      rw [add_div]
      linarith
    calc
      _ ≤ D * (1 / t + retainedEnvironmentPeriodError W r t) := hmain
      _ ≤ D * ((1 + K ^ 2) / t) := mul_le_mul_of_nonneg_left hsum hD
      _ = _ := by ring
  obtain ⟨b, hb⟩ := eventually_atTop.mp hevent
  refine ⟨D * (1 + K ^ 2), max b (max x 1), by positivity,
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1)
      ((le_max_right x 1).trans (le_max_right _ _)),
    (le_max_left x 1).trans (le_max_right _ _), ?_⟩
  exact fun t ht => hb t ((le_max_left _ _).trans ht)

/-- Both rates are constructed from the original model parameters. -/
theorem physical_retained_environment_rates (r m : ℝ) (hr : r ≠ 0) :
    ∃ W : ℝ → Mat4, NormalizedPhysicalFlow r m W ∧
      (∃ K b : ℝ, 0 ≤ K ∧ 0 < b ∧ ∀ t ≥ b,
        (0 ≤ retainedEnvironmentEigenvalue W t - 1 / 2 ∧
          retainedEnvironmentEigenvalue W t - 1 / 2 ≤ K ^ 2 / t ^ 2) ∧
        retainedEnvironmentPeriodError W r t ≤ K ^ 2 / t ^ 2) ∧
      ∀ x > 0, ∃ C b : ℝ, 0 ≤ C ∧ 0 < b ∧ x ≤ b ∧ ∀ t ≥ b,
        |flowResponse W x (periodShift r t) - flowResponse W x t| +
          |retainedFlowNoiseAmplitude W x (periodShift r t) -
            retainedFlowNoiseAmplitude W x t| ≤ C / t := by
  obtain ⟨W, hW⟩ := normalized_physical_flow_exists r m hr
  exact ⟨W, hW, physical_retained_environment_inverse_square r m hr W hW,
    fun x hx => physical_retained_environment_period_rate r m hr W hW x hx⟩

end Inflation.Modulation

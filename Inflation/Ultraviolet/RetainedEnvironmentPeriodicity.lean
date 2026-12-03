import Inflation.Ultraviolet.RetainedEnvironmentLimit
import Inflation.Ultraviolet.Corollaries

/-!
# Periodicity of the BD replacement channel

The retained entropy covariance is evaluated separately at each preparation
scale. The period-error bound follows from the response estimate and the environmental
increment of that same normalized BD flow.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation
open Filter Topology Set
open scoped Matrix.Norms.L2Operator ComplexOrder

/-- The period-error bound for the retained marginal and the ultraviolet tails. -/
theorem StateChannelConclusion.retained_environment_periodicity
    {d : UltravioletData} {a cK : ℝ} {W : ℝ → Mat4} {M : ℝ → PositiveModes}
    (h : UltravioletHypotheses d a cK) (hW : StateChannelConclusion d a W M)
    (x : ℝ) (hx : 0 < x) :
    ∃ C b : ℝ, 0 ≤ C ∧ 0 < b ∧ x ≤ b ∧ ∀ t ≥ b,
      |flowResponse W x (periodShift d.rInf t) - flowResponse W x t| +
        |retainedFlowNoiseAmplitude W x (periodShift d.rInf t) -
          retainedFlowNoiseAmplitude W x t| ≤
        C * (d.epsUV t + retainedEnvironmentPeriodError W d.rInf t) := by
  have hzero : (0 : Mat2).PosSemidef := by
    simpa using Matrix.posSemidef_self_mul_conjTranspose (0 : Mat2)
  obtain ⟨C, Cy, Cs, b0, hC, _hCy, _hCs, hb0, _hxb0, hbound⟩ :=
    hW.quantitative 0 hzero (fun _ => (1 / 2 : ℝ) • (1 : Mat4)) (fun _ => 0)
      (fun _ _ => by simp) tendsto_const_nhds x hx
  have hnu := (retainedEnvironmentEigenvalue_tendsto d.toUV W hW.symplectic hW.normalized).comp
    (periodShift_tendsto h.rInf_ne_zero)
  have hnuBound : ∀ᶠ t in atTop, retainedEnvironmentEigenvalue W (periodShift d.rInf t) < 2 :=
    hnu.eventually (gt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 2))
  have hresponse := normalized_response_eventually_bounded d.toUV W hW.symplectic hW.normalized
  have hevent : ∀ᶠ t in atTop,
      |flowResponse W x (periodShift d.rInf t) - flowResponse W x t| +
        |retainedFlowNoiseAmplitude W x (periodShift d.rInf t) -
          retainedFlowNoiseAmplitude W x t| ≤
        (3 * C + (1 + 4 * ‖W x‖ ^ 2)) *
          (d.epsUV t + retainedEnvironmentPeriodError W d.rInf t) := by
    filter_upwards [hnuBound, hresponse, eventually_ge_atTop b0,
      eventually_ge_atTop a] with t hnt hrt htb hta
    have ht : 0 < t := hb0.trans_le htb
    have hs : 0 < periodShift d.rInf t := ht.trans_le (periodShift_ge h.rInf_ne_zero ht.le)
    have he : 0 ≤ d.epsUV t := by
      unfold UltravioletData.epsUV
      exact add_nonneg (add_nonneg (h.exact_osc_nonneg hta) (h.exact_rem_nonneg t))
        (h.exact_turn_nonneg hta)
    have hd : |flowResponse W x (periodShift d.rInf t) - flowResponse W x t| ≤ C * d.epsUV t :=
      (le_add_of_nonneg_right (abs_nonneg _)).trans (hbound t htb).1
    have hb := retained_environment_periodic_bound (hW.symplectic x hx)
      (hW.symplectic _ hs) (hW.symplectic t ht) (hrt x) hnt.le hC he hd
    norm_num only [show (1 : ℝ) + 2 = 3 by norm_num] at hb
    simpa only [retainedEnvironmentPeriodError] using hb
  obtain ⟨b, hb⟩ := eventually_atTop.mp hevent
  refine ⟨3 * C + (1 + 4 * ‖W x‖ ^ 2), max b (max x 1), by positivity,
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1)
      ((le_max_right x 1).trans (le_max_right _ _)),
    (le_max_left x 1).trans (le_max_right _ _), ?_⟩
  exact fun t ht => hb t ((le_max_left _ _).trans ht)

/-- Both retained-channel invariant increments tend to zero on the same period. -/
theorem StateChannelConclusion.retained_environment_increments_tendsto
    {d : UltravioletData} {a cK : ℝ} {W : ℝ → Mat4} {M : ℝ → PositiveModes}
    (h : UltravioletHypotheses d a cK) (hW : StateChannelConclusion d a W M)
    (x : ℝ) (hx : 0 < x) :
    Tendsto (fun t =>
      |flowResponse W x (periodShift d.rInf t) - flowResponse W x t| +
      |retainedFlowNoiseAmplitude W x (periodShift d.rInf t) -
        retainedFlowNoiseAmplitude W x t|) atTop (𝓝 (0 : ℝ)) := by
  obtain ⟨C, b, _hC, _hb, _hxb, hbound⟩ := hW.retained_environment_periodicity h x hx
  have htail := h.epsUV_tends.add
    (retainedEnvironmentPeriodError_tendsto d.toUV W h.rInf_ne_zero hW.symplectic hW.normalized)
  have hlimit : Tendsto (fun t => C * (d.epsUV t + retainedEnvironmentPeriodError W d.rInf t))
      atTop (𝓝 (0 : ℝ)) := by
    simpa only [zero_add, mul_zero, UltravioletData.toUV, UltravioletData.coefficients]
      using htail.const_mul C
  apply squeeze_zero'
    (Eventually.of_forall (fun _ => add_nonneg (abs_nonneg _) (abs_nonneg _))) _ hlimit
  filter_upwards [eventually_ge_atTop b] with t ht
  exact hbound t ht

/-- The original coefficient hypotheses construct the same BD modes and
flow for the fixed-environment theorem and its retained-environment corollary. -/
theorem ultraviolet_retained_environment (d : UltravioletData) {a cK : ℝ}
    (h : UltravioletHypotheses d a cK) :
    ∃ W : ℝ → Mat4, ∃ M : ℝ → PositiveModes, StateChannelConclusion d a W M ∧
      Tendsto (retainedEnvironmentEigenvalue W) atTop (𝓝 (1 / 2 : ℝ)) ∧
      Tendsto (fun t => retainedEnvironmentPeriodError W d.rInf t) atTop (𝓝 (0 : ℝ)) ∧
      ∀ x > 0, (∃ C b : ℝ, 0 ≤ C ∧ 0 < b ∧ x ≤ b ∧ ∀ t ≥ b,
        |flowResponse W x (periodShift d.rInf t) - flowResponse W x t| +
          |retainedFlowNoiseAmplitude W x (periodShift d.rInf t) -
            retainedFlowNoiseAmplitude W x t| ≤
          C * (d.epsUV t + retainedEnvironmentPeriodError W d.rInf t)) ∧
        Tendsto (fun t =>
          |flowResponse W x (periodShift d.rInf t) - flowResponse W x t| +
          |retainedFlowNoiseAmplitude W x (periodShift d.rInf t) -
            retainedFlowNoiseAmplitude W x t|) atTop (𝓝 (0 : ℝ)) := by
  obtain ⟨W, M, hW⟩ := ultraviolet_state_channel d h
  exact ⟨W, M, hW,
    retainedEnvironmentEigenvalue_tendsto d.toUV W hW.symplectic hW.normalized,
    retainedEnvironmentPeriodError_tendsto d.toUV W h.rInf_ne_zero hW.symplectic hW.normalized,
    fun x hx => ⟨hW.retained_environment_periodicity h x hx,
      hW.retained_environment_increments_tendsto h x hx⟩⟩

end Inflation

import Inflation.Modulation.EndpointRemainders

/-! Integrability and one-sided boundary conditions of the explicitly
subtracted endpoint remainders. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Modulation
open MeasureTheory Set Filter Topology

theorem bounded_unit_interval_integrable (f : ℝ → ℂ)
    (hf : ContinuousOn f (Ioo (0 : ℝ) 1)) (K : ℝ)
    (hb : ∀ z ∈ Ioo (0 : ℝ) 1,‖f z‖≤K) : IntegrableOn f (Icc (0 : ℝ) 1) := by
  have hi : IntegrableOn f (Ioo (0 : ℝ) 1) := by
    apply (integrable_const K).mono' (hf.aestronglyMeasurable measurableSet_Ioo)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    exact hb z hz
  exact (integrableOn_Icc_iff_integrableOn_Ioo (by finiteness) (by finiteness)).mpr hi

theorem endpointRemainders_integrable (rho : ℝ) (u : EndpointSmooth) :
    IntegrableOn (endpointRemainder0 rho u) (Icc (0 : ℝ) 1) ∧
    IntegrableOn (endpointRemainder01 rho u) (Icc (0 : ℝ) 1) ∧
    IntegrableOn (endpointRemainder1 rho u) (Icc (0 : ℝ) 1) ∧
    IntegrableOn (endpointRemainder11 rho u) (Icc (0 : ℝ) 1) ∧
    IntegrableOn (endpointRemainder12 rho u) (Icc (0 : ℝ) 1) := by
  have hp : ContinuousOn (imaginaryPower rho) (Ioo (0 : ℝ) 1) :=
    fun z hz => (imaginaryPower_hasDerivAt rho z hz.1).continuousAt.continuousWithinAt
  have h0 : ContinuousOn u.remainder.value (Ioo (0 : ℝ) 1) :=
    u.remainder.value_continuous.mono Ioo_subset_Icc_self
  have h1 : ContinuousOn u.remainder.first (Ioo (0 : ℝ) 1) :=
    u.remainder.first_continuous.mono Ioo_subset_Icc_self
  have h2 : ContinuousOn u.remainder.second (Ioo (0 : ℝ) 1) :=
    u.remainder.second_continuous.mono Ioo_subset_Icc_self
  have hi : ContinuousOn (fun z : ℝ => ((z : ℂ)⁻¹)) (Ioo (0 : ℝ) 1) := by
    intro z hz
    exact (Complex.continuous_ofReal.continuousAt.inv₀ (Complex.ofReal_ne_zero.mpr hz.1.ne')).continuousWithinAt
  have hc0 : ContinuousOn (endpointRemainder0 rho u) (Ioo (0 : ℝ) 1) := hp.mul h0
  have hc01 : ContinuousOn (endpointRemainder01 rho u) (Ioo (0 : ℝ) 1) := by
    unfold endpointRemainder01
    simp only [div_eq_mul_inv]
    fun_prop
  have hc1 : ContinuousOn (endpointRemainder1 rho u) (Ioo (0 : ℝ) 1) := by
    unfold endpointRemainder1
    fun_prop
  have hc11 : ContinuousOn (endpointRemainder11 rho u) (Ioo (0 : ℝ) 1) := by
    unfold endpointRemainder11
    fun_prop
  have hc12 : ContinuousOn (endpointRemainder12 rho u) (Ioo (0 : ℝ) 1) := by
    unfold endpointRemainder12
    simp only [div_eq_mul_inv]
    fun_prop
  obtain ⟨K,hK,hb⟩ := endpoint_remainder_bounds rho u
  have hsmall {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) : K*z≤K := by nlinarith [hz.2]
  exact ⟨bounded_unit_interval_integrable _ hc0 K (fun z hz => (hb z ⟨hz.1,hz.2.le⟩).1.trans (hsmall hz)),
    bounded_unit_interval_integrable _ hc01 K (fun z hz => (hb z ⟨hz.1,hz.2.le⟩).2.1),
    bounded_unit_interval_integrable _ hc1 K (fun z hz => (hb z ⟨hz.1,hz.2.le⟩).2.2.1.trans (hsmall hz)),
    bounded_unit_interval_integrable _ hc11 K (fun z hz => (hb z ⟨hz.1,hz.2.le⟩).2.2.2.1.trans (hsmall hz)),
    bounded_unit_interval_integrable _ hc12 K (fun z hz => (hb z ⟨hz.1,hz.2.le⟩).2.2.2.2)⟩

theorem unit_endpoint_zero_limit (f : ℝ → ℂ) (K : ℝ)
    (hb : ∀ z ∈ Ioc (0 : ℝ) 1,‖f z‖≤K*z) :
    Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
  have ht : Tendsto (fun z : ℝ => K*z) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    have hc : Continuous (fun z : ℝ => K*z) := continuous_const.mul continuous_id
    simpa only [mul_zero] using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  apply squeeze_zero_norm' ?_ ht
  filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ)<1)] with z hz
  exact hb z hz

theorem endpointRemainders_zero_limits (rho : ℝ) (u : EndpointSmooth) :
    Tendsto (endpointRemainder0 rho u) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) ∧
    Tendsto (endpointRemainder1 rho u) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) ∧
    Tendsto (endpointRemainder11 rho u) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
  obtain ⟨K,_,hb⟩ := endpoint_remainder_bounds rho u
  exact ⟨unit_endpoint_zero_limit _ K (fun z hz => (hb z hz).1),
    unit_endpoint_zero_limit _ K (fun z hz => (hb z hz).2.2.1),
    unit_endpoint_zero_limit _ K (fun z hz => (hb z hz).2.2.2.1)⟩

end Inflation.Modulation

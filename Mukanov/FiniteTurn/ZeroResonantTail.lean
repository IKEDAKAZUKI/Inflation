import Mukanov.FiniteTurn.InitialData

/-! The original finite tanh turn has zero ultraviolet coupling. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mukanov
open Filter Topology

theorem tanh_exponential_ratio (t : ℝ) :
    Real.tanh t=(Real.exp (2*t)-1)/(Real.exp (2*t)+1) := by
  rw [Real.tanh_eq]
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  rw [show 2*t=t+t by ring,Real.exp_add,Real.exp_neg]
  field_simp
  <;> ring

theorem positive_width_tanh_past_limit (c w : ℝ) (hw : 0<w) :
    Tendsto (fun N : ℝ => Real.tanh ((N-c)/w)) atBot (𝓝 (-1:ℝ)) := by
  have haff : Tendsto (fun N : ℝ => 2*((N-c)/w)) atBot atBot := by
    apply tendsto_atBot.2
    intro b
    filter_upwards [eventually_le_atBot (c+w*b/2)] with N hN
    have hb : (N-c)/w ≤ b/2 := (div_le_iff₀ hw).mpr (by nlinarith)
    linarith
  have hex : Tendsto (fun N : ℝ => Real.exp (2*((N-c)/w))) atBot (𝓝 (0:ℝ)) :=
    Real.tendsto_exp_atBot.comp haff
  have hc : Tendsto (fun _ : ℝ => (1:ℝ)) atBot (𝓝 (1:ℝ)) := tendsto_const_nhds
  have h := (hex.sub hc).div (hex.add hc) (by norm_num : (0:ℝ)+1 ≠ 0)
  simp only [zero_sub,zero_add,div_one] at h
  convert! h using 1
  funext N
  exact tanh_exponential_ratio _

theorem finite_turn_profile_past_zero (r0 Non Noff w : ℝ) (hw : 0<w) :
    Tendsto (finiteTurnProfile r0 Non Noff w) atBot (𝓝 (0:ℝ)) := by
  have h := (tendsto_const_nhds (x := r0/2)).mul
    ((positive_width_tanh_past_limit Non w hw).sub (positive_width_tanh_past_limit Noff w hw))
  change Tendsto (fun N : ℝ => r0/2*(Real.tanh ((N-Non)/w)-Real.tanh ((N-Noff)/w))) atBot (𝓝 (0:ℝ))
  simpa only [sub_self,mul_zero] using h

theorem finiteN_uv_to_past {epsilon : ℝ} (he : epsilon<1) :
    Tendsto (finiteN epsilon) atTop atBot := by
  have ha : 0<1-epsilon := sub_pos.mpr he
  apply tendsto_atBot.2
  intro b
  filter_upwards [eventually_ge_atTop (Real.exp (-(1-epsilon)*b)/(1-epsilon))] with x hx
  have hmul : Real.exp (-(1-epsilon)*b) ≤ (1-epsilon)*x := by
    simpa only [mul_comm] using (div_le_iff₀ ha).mp hx
  have hlog := Real.log_le_log (Real.exp_pos (-(1-epsilon)*b)) hmul
  rw [Real.log_exp] at hlog
  unfold finiteN
  apply (div_le_iff₀ ha).mpr
  nlinarith

/-- Same profile and slow-roll time map have zero ultraviolet coupling. -/
theorem finite_turn_original_uv_zero (p : FiniteTurnParameters) :
    Tendsto (finiteTurnAtScale p) atTop (𝓝 (0:ℝ)) :=
  (finite_turn_profile_past_zero p.r0 p.Non p.Noff p.width p.width_pos).comp
    (finiteN_uv_to_past p.epsilon_lt_one)

/-- The original finite turn admits no nonzero resonant ultraviolet limit. -/
theorem finite_turn_no_nonzero_uv_limit (p : FiniteTurnParameters) (rInf : ℝ) (hr : rInf ≠ 0) :
    ¬ Tendsto (finiteTurnAtScale p) atTop (𝓝 rInf) := by
  intro h
  exact hr (tendsto_nhds_unique h (finite_turn_original_uv_zero p))

end Mukanov

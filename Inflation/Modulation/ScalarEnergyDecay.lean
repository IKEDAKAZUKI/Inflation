import Inflation.Modulation.PhysicalRegularity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Explicit integrating-factor estimates for the decaying perturbation in
the late-time system. The constants are fixed before the time variable. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Modulation
open Set Filter Topology

theorem scalar_nonincreasing_on_halfline (f fp : ℝ → ℝ)
    (hd : ∀ t≥0,HasDerivAt f (fp t) t) (hsign : ∀ t≥0,fp t≤0) :
    ∀ t≥0,f t≤f 0 := by
  have hanti : AntitoneOn f (Ici (0 : ℝ)) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => hsign t (interior_subset ht))
  exact fun t ht => hanti (show (0 : ℝ) ∈ Ici (0 : ℝ) from by simp) ht ht

theorem scalar_integrable_growth_bound (H Hp : ℝ → ℝ) (C : ℝ) (hC : 0≤C)
    (hd : ∀ t≥0,HasDerivAt H (Hp t) t)
    (hH : ∀ t≥0,0≤H t)
    (hineq : ∀ t≥0,Hp t≤C*Real.exp (-2*t)*H t) :
    ∀ t≥0,H t≤H 0*Real.exp (C/2) := by
  let factor := fun t => Real.exp ((C/2)*Real.exp (-2*t))
  let F := fun t => H t*factor t
  let Fp := fun t => factor t*(Hp t-C*Real.exp (-2*t)*H t)
  have hdF (t : ℝ) (ht : 0≤t) : HasDerivAt F (Fp t) t := by
    have he := (((hasDerivAt_id t).const_mul (-2)).exp.const_mul (C/2)).exp
    convert! (hd t ht).mul he using 1
    dsimp [Fp,factor]
    ring
  have hsign (t : ℝ) (ht : 0≤t) : Fp t≤0 :=
    mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (hineq t ht))
  intro t ht
  have he := scalar_nonincreasing_on_halfline F Fp hdF hsign t ht
  have hfac : 1≤factor t := Real.one_le_exp_iff.mpr (mul_nonneg (div_nonneg hC (by norm_num)) (Real.exp_pos _).le)
  calc
    H t ≤ H t*factor t := by nlinarith [hH t ht]
    _ ≤ F 0 := he
    _ = _ := by simp [F,factor]

/-- Stable energy decays exponentially under an exponentially decaying source. -/
theorem scalar_stable_energy_bound (E Ep : ℝ → ℝ) (a B : ℝ)
    (_ha : 0<a) (ha2 : a<2) (hB : 0≤B)
    (hd : ∀ t≥0,HasDerivAt E (Ep t) t)
    (hineq : ∀ t≥0,Ep t≤-a*E t+B*Real.exp (-2*t)) :
    ∀ t≥0,E t≤(E 0+B/(2-a))*Real.exp (-a*t) := by
  let c := B/(2-a)
  have hc : (2-a)*c=B := by dsimp [c]; field_simp [(sub_pos.mpr ha2).ne']
  have hc0 : 0≤c := div_nonneg hB (sub_pos.mpr ha2).le
  let F := fun t => (E t+c*Real.exp (-2*t))*Real.exp (a*t)
  let Fp := fun t => (Ep t-2*c*Real.exp (-2*t)+a*(E t+c*Real.exp (-2*t)))*Real.exp (a*t)
  have hdF (t : ℝ) (ht : 0≤t) : HasDerivAt F (Fp t) t := by
    have he := (((hasDerivAt_id t).const_mul (-2)).exp).const_mul c
    have haexp := ((hasDerivAt_id t).const_mul a).exp
    convert! ((hd t ht).add he).mul haexp using 1
    dsimp [Fp]
    ring
  have hsign (t : ℝ) (ht : 0≤t) : Fp t≤0 := by
    apply mul_nonpos_of_nonpos_of_nonneg _ (Real.exp_pos _).le
    have h := hineq t ht
    nlinarith [congrArg (fun u => u*Real.exp (-2*t)) hc]
  intro t ht
  have hf := scalar_nonincreasing_on_halfline F Fp hdF hsign t ht
  have hm := mul_le_mul_of_nonneg_right hf (Real.exp_pos (-a*t)).le
  have hex : Real.exp (a*t)*Real.exp (-a*t)=1 := by rw [← Real.exp_add]; simp
  dsimp [F] at hm
  rw [mul_assoc,hex,mul_one] at hm
  simp only [mul_zero,Real.exp_zero,mul_one] at hm
  have hn : 0≤c*Real.exp (-2*t) := mul_nonneg hc0 (Real.exp_pos _).le
  exact (le_add_of_nonneg_right hn).trans hm

theorem scalar_stable_energy_tendsto (E Ep : ℝ → ℝ) (a B : ℝ)
    (ha : 0<a) (ha2 : a<2) (hB : 0≤B)
    (hd : ∀ t≥0,HasDerivAt E (Ep t) t)
    (hE : ∀ t≥0,0≤E t)
    (hineq : ∀ t≥0,Ep t≤-a*E t+B*Real.exp (-2*t)) :
    Tendsto E atTop (𝓝 (0 : ℝ)) := by
  have he : Tendsto (fun t => Real.exp (-a*t)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [Real.rpow_zero,one_mul] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 a ha
  have ht : Tendsto (fun t => (E 0+B/(2-a))*Real.exp (-a*t)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul he
  apply squeeze_zero' ?_ ?_ ht
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact hE t ht
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact scalar_stable_energy_bound E Ep a B ha ha2 hB hd hineq t ht

end Inflation.Modulation

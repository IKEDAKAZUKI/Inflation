import Inflation.Modulation.LateConvergence

/-! Quantitative convergence of the center coordinate from its integrable
exponential derivative, using the already constructed center limit. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Modulation
open Filter Topology Set

theorem scalar_exponential_tail_bound (f fp : ℝ → ℝ) (B c : ℝ) (_hB : 0≤B)
    (hd : ∀ t≥0,HasDerivAt f (fp t) t)
    (hb : ∀ t≥0,|fp t|≤B*Real.exp (-2*t))
    (hl : Tendsto f atTop (𝓝 c)) :
    ∀ t≥0,|f t-c|≤(B/2)*Real.exp (-2*t) := by
  let F := fun t => f t+(B/2)*Real.exp (-2*t)
  let G := fun t => -f t+(B/2)*Real.exp (-2*t)
  have hFder (t : ℝ) (ht : 0≤t) : HasDerivAt F (fp t-B*Real.exp (-2*t)) t := by
    convert! (hd t ht).add ((((hasDerivAt_id t).const_mul (-2)).exp).const_mul (B/2)) using 1
    simp only [id_eq]
    ring
  have hGder (t : ℝ) (ht : 0≤t) : HasDerivAt G (-fp t-B*Real.exp (-2*t)) t := by
    convert! (hd t ht).neg.add ((((hasDerivAt_id t).const_mul (-2)).exp).const_mul (B/2)) using 1
    simp only [id_eq]
    ring
  have hantiF : AntitoneOn F (Ici (0 : ℝ)) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun t ht => (hFder t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hFder t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => sub_nonpos.mpr ((le_abs_self _).trans (hb t (interior_subset ht))))
  have hantiG : AntitoneOn G (Ici (0 : ℝ)) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun t ht => (hGder t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hGder t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => sub_nonpos.mpr ((neg_le_abs _).trans (hb t (interior_subset ht))))
  have he : Tendsto (fun t : ℝ => Real.exp (-2*t)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [Real.rpow_zero,one_mul] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 2 (by norm_num)
  have hlF : Tendsto F atTop (𝓝 c) := by simpa only [mul_zero,add_zero] using hl.add (he.const_mul (B/2))
  have hlG : Tendsto G atTop (𝓝 (-c)) := by simpa only [mul_zero,add_zero] using hl.neg.add (he.const_mul (B/2))
  intro t ht
  have hF : c≤F t := le_of_tendsto hlF (by
    filter_upwards [eventually_ge_atTop t] with s hs
    exact hantiF ht (ht.trans hs) hs)
  have hG : -c≤G t := le_of_tendsto hlG (by
    filter_upwards [eventually_ge_atTop t] with s hs
    exact hantiG ht (ht.trans hs) hs)
  dsimp [F,G] at hF hG
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem late_center_sharp_rate (r m : ℝ) (hr : r ≠ 0) (y : ℝ → Row4)
    (hy : LatePerturbedSolution r m y) (c : ℝ)
    (hl : Tendsto y atTop (𝓝 (packRow c 0 0 0))) :
    ∃ C : ℝ,0<C ∧ ∀ t≥0,|y t (0,0)-c|≤C*Real.exp (-2*t) := by
  obtain ⟨⟨H,hH,hbound⟩,_⟩ := late_solution_energy_bounds r m hr y hy
  obtain ⟨B,hB,hforcing⟩ := late_center_forcing_bound r m hr
  let fp := fun t => Real.exp (-2*t)*latePerturbationAction r m (y t) (0,0)
  have hd (t : ℝ) (ht : 0≤t) : HasDerivAt (fun t => y t (0,0)) (fp t) t := by
    have h := hasDerivAt_pi.mp (hy t ht) (0,0)
    simpa [fp,lateDecoupledAction,packRow] using h
  have hb (t : ℝ) (ht : 0≤t) : |fp t|≤Real.sqrt (B*H)*Real.exp (-2*t) := by
    have hforce : |latePerturbationAction r m (y t) (0,0)|≤Real.sqrt (B*H) := by
      apply (Real.le_sqrt (abs_nonneg _) (mul_nonneg hB.le hH.le)).mpr
      rw [sq_abs]
      exact (hforcing (y t)).trans (mul_le_mul_of_nonneg_left (hbound t ht) hB.le)
    dsimp [fp]
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    nlinarith [Real.exp_pos (-2*t)]
  have hc : Tendsto (fun t => y t (0,0)) atTop (𝓝 c) := tendsto_pi_nhds.mp hl (0,0)
  refine ⟨Real.sqrt (B*H)/2,by positivity,?_⟩
  exact scalar_exponential_tail_bound _ fp _ c (Real.sqrt_nonneg _) hd hb hc

end Inflation.Modulation

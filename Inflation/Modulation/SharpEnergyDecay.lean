import Inflation.Modulation.ScalarEnergyDecay

/-! Exponential forcing bounds with independent energy and source exponents. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Modulation
open Set Filter Topology

theorem scalar_exponential_forcing_bound (E Ep : ℝ → ℝ) (a b B : ℝ)
    (_ha : 0<a) (hab : a<b) (hB : 0≤B)
    (hd : ∀ t≥0,HasDerivAt E (Ep t) t)
    (hineq : ∀ t≥0,Ep t≤-a*E t+B*Real.exp (-b*t)) :
    ∀ t≥0,E t≤(E 0+B/(b-a))*Real.exp (-a*t) := by
  let c := B/(b-a)
  have hc : (b-a)*c=B := by dsimp [c]; field_simp [(sub_pos.mpr hab).ne']
  have hc0 : 0≤c := div_nonneg hB (sub_pos.mpr hab).le
  let F := fun t => (E t+c*Real.exp (-b*t))*Real.exp (a*t)
  let Fp := fun t => (Ep t-b*c*Real.exp (-b*t)+a*(E t+c*Real.exp (-b*t)))*Real.exp (a*t)
  have hdF (t : ℝ) (ht : 0≤t) : HasDerivAt F (Fp t) t := by
    have he := (((hasDerivAt_id t).const_mul (-b)).exp).const_mul c
    have haexp := ((hasDerivAt_id t).const_mul a).exp
    convert! ((hd t ht).add he).mul haexp using 1
    dsimp [Fp]
    ring
  have hsign (t : ℝ) (ht : 0≤t) : Fp t≤0 := by
    apply mul_nonpos_of_nonpos_of_nonneg _ (Real.exp_pos _).le
    have h := hineq t ht
    nlinarith [congrArg (fun u => u*Real.exp (-b*t)) hc]
  intro t ht
  have hf := scalar_nonincreasing_on_halfline F Fp hdF hsign t ht
  have hm := mul_le_mul_of_nonneg_right hf (Real.exp_pos (-a*t)).le
  have hex : Real.exp (a*t)*Real.exp (-a*t)=1 := by rw [← Real.exp_add]; simp
  dsimp [F] at hm
  rw [mul_assoc,hex,mul_one] at hm
  simp only [mul_zero,Real.exp_zero,mul_one] at hm
  have hn : 0≤c*Real.exp (-b*t) := mul_nonneg hc0 (Real.exp_pos _).le
  exact (le_add_of_nonneg_right hn).trans hm

end Inflation.Modulation

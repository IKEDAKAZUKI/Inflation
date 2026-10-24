import Inflation.Modulation.ShiftedLyapunov
import Inflation.Modulation.LateConvergence

/-! Every strict subgap exponent controls the stable vector norm. The energy
exponent is twice the requested vector exponent. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Modulation
open Filter Topology Set Features

theorem shifted_forcing_bound (r m g : ℝ) (hr : r ≠ 0) :
    ∃ C : ℝ,0<C ∧ ∀ y : Row4,
      shiftedForcingSquare (physicalMassSq r m) g (latePerturbationAction r m y)≤
      C*lyapunovEnergy (physicalMassSq r m) y := by
  have hc := latePerturbationAction_continuous r m
  have hg : Continuous (fun y => shiftedForcingSquare (physicalMassSq r m) g (latePerturbationAction r m y)) := by
    unfold shiftedForcingSquare
    fun_prop
  have hs : QuadraticScaling (fun y => shiftedForcingSquare (physicalMassSq r m) g (latePerturbationAction r m y)) := by
    intro c y
    change shiftedForcingSquare _ _ (latePerturbationAction r m (c • y))=_
    rw [latePerturbationAction_smul]
    simp only [shiftedForcingSquare,Pi.smul_apply,smul_eq_mul]
    ring
  obtain ⟨C,hC,hb⟩ := quadratic_energy_domination _ _
    (lyapunovEnergy_continuous _) (lyapunovEnergy_scaling _)
    (lyapunovEnergy_positive _ (physicalMassSq_pos r m hr)) hg hs
  exact ⟨C,hC,fun y => (le_abs_self _).trans (hb y)⟩

theorem late_stable_sharp_rate (r m g : ℝ) (hr : r ≠ 0)
    (hg0 : 0<g) (hg : g<decayGap r m) (y : ℝ → Row4)
    (hy : LatePerturbedSolution r m y) :
    ∃ C : ℝ,0<C ∧ ∀ t≥0,‖stablePart (y t)‖≤C*Real.exp (-g*t) := by
  let M := physicalMassSq r m
  obtain ⟨htau,hd,hg15⟩ := shifted_domain r m g hr hg
  have hg3 : 3-g ≠ 0 := by linarith
  obtain ⟨⟨H,hH,hbound⟩,_⟩ := late_solution_energy_bounds r m hr y hy
  obtain ⟨C,hC,hforcing⟩ := shifted_forcing_bound r m g hr
  let E := fun t => shiftedEnergy M g (y t)
  let Ep := fun t => shiftedSlope M g (y t)
    (lateDecoupledAction M (y t)+Real.exp (-2*t) • latePerturbationAction r m (y t))
  have hder (t : ℝ) (ht : 0≤t) : HasDerivAt E (Ep t) t :=
    shiftedEnergy_hasDerivAt M g y _ t (hy t ht)
  have hineq (t : ℝ) (ht : 0≤t) : Ep t≤-(2*g)*E t+(C*H)*Real.exp (-4*t) := by
    dsimp [Ep]
    rw [shiftedSlope_linear,shifted_energy_dissipation M g htau.ne' hd.ne' hg3]
    have hyoung := shifted_forcing_young M g (Real.exp (-2*t)) (y t) (latePerturbationAction r m (y t))
    have hb := (hforcing (y t)).trans (mul_le_mul_of_nonneg_left (hbound t ht) hC.le)
    have hmul := mul_le_mul_of_nonneg_left hb (sq_nonneg (Real.exp (-2*t)))
    have hex : Real.exp (-2*t)^2=Real.exp (-4*t) := by
      rw [pow_two,← Real.exp_add]
      congr 1
      ring
    rw [hex] at hyoung hmul
    dsimp [E,M] at *
    nlinarith only [hyoung,hmul]
  have henergy := scalar_exponential_forcing_bound E Ep (2*g) 4 (C*H)
    (by positivity) (by linarith) (mul_nonneg hC.le hH.le) hder hineq
  let K := E 0+C*H/(4-2*g)
  have hK : 0<K := by
    have hE := shiftedEnergy_nonneg M g htau hd (y 0)
    dsimp [K,E]
    have hp : 0<C*H/(4-2*g) := div_pos (mul_pos hC hH) (by linarith)
    linarith
  obtain ⟨a,b,ha,hb,hcomp⟩ := quadratic_norm_comparison (shiftedFullEnergy M g)
    (shiftedFullEnergy_continuous M g) (shiftedFullEnergy_scaling M g)
    (shiftedFullEnergy_positive M g htau hd)
  have heq (t : ℝ) : shiftedFullEnergy M g (stablePart (y t))=E t := by
    simp [shiftedFullEnergy,shiftedEnergy,stablePart,packRow,E]
  refine ⟨Real.sqrt (K/a),Real.sqrt_pos.mpr (div_pos hK ha),?_⟩
  intro t ht
  have hc := (hcomp (stablePart (y t))).1
  rw [heq] at hc
  have hboundE : E t≤K*Real.exp (-2*g*t) := by
    simpa only [neg_mul] using henergy t ht
  have hex : Real.exp (-g*t)^2=Real.exp (-2*g*t) := by
    rw [pow_two,← Real.exp_add]
    congr 1
    ring
  have hn : ‖stablePart (y t)‖^2≤(K/a)*Real.exp (-g*t)^2 := by
    have hh : a*‖stablePart (y t)‖^2≤K*Real.exp (-g*t)^2 := by rw [hex];exact hc.trans hboundE
    have hhdiv : ‖stablePart (y t)‖^2≤(K*Real.exp (-g*t)^2)/a :=
      (le_div_iff₀ ha).mpr (by simpa only [mul_comm] using hh)
    convert! hhdiv using 1 <;> ring
  have hs := Real.sq_sqrt (div_nonneg hK.le ha.le)
  have hp := Real.exp_pos (-g*t)
  have hs0 := Real.sqrt_nonneg (K/a)
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hs0 hp.le)).mp
  rw [mul_pow,hs]
  exact hn

end Inflation.Modulation

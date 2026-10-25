import Inflation.Modulation.LateStableBounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Convergence to the center axis for the exact perturbed late system.
The limit is obtained from the physical dynamics and an integrable center derivative. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Modulation
open MeasureTheory Set Filter Topology Features

/-- The explicit energy bounds control the original vector and its stable projection. -/
theorem late_solution_vector_bounds (r m : ℝ) (hr : r ≠ 0) (y : ℝ → Row4)
    (hy : LatePerturbedSolution r m y) :
    (∃ K : ℝ,0<K ∧ ∀ t≥0,‖y t‖≤K) ∧
      Tendsto (fun t => stablePart (y t)) atTop (𝓝 (0 : Row4)) := by
  have hM := physicalMassSq_pos r m hr
  obtain ⟨⟨H,hH,hbound⟩,hstable⟩ := late_solution_energy_bounds r m hr y hy
  obtain ⟨a,b,ha,hb,henergy⟩ := quadratic_norm_comparison (lyapunovEnergy (physicalMassSq r m))
    (lyapunovEnergy_continuous _) (lyapunovEnergy_scaling _) (lyapunovEnergy_positive _ hM)
  have hnorm (t : ℝ) (ht : 0≤t) : ‖y t‖≤Real.sqrt (H/a) := by
    apply (Real.le_sqrt (norm_nonneg _) (div_nonneg hH.le ha.le)).mpr
    apply (le_div_iff₀ ha).mpr
    simpa only [mul_comm] using (henergy (y t)).1.trans (hbound t ht)
  refine ⟨⟨Real.sqrt (H/a)+1,by positivity,fun t ht => (hnorm t ht).trans (by linarith)⟩,?_⟩
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hnormStable (t : ℝ) : ‖stablePart (y t)‖≤Real.sqrt (stableEnergy (physicalMassSq r m) (y t)/a) := by
    apply (Real.le_sqrt (norm_nonneg _) (div_nonneg (stableEnergy_nonneg _ hM _) ha.le)).mpr
    apply (le_div_iff₀ ha).mpr
    simpa only [mul_comm,stablePart_energy] using (henergy (stablePart (y t))).1
  have hh : Tendsto (fun t => Real.sqrt (stableEnergy (physicalMassSq r m) (y t)/a)) atTop (𝓝 (0 : ℝ)) := by
    have hs := Real.continuous_sqrt.continuousAt.tendsto.comp (hstable.div_const a)
    simpa only [zero_div,Real.sqrt_zero,Function.comp_def] using hs
  exact squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) (Eventually.of_forall hnormStable) hh

/-- The center forcing is quadratically controlled by the same positive energy. -/
theorem late_center_forcing_bound (r m : ℝ) (hr : r ≠ 0) :
    ∃ C : ℝ,0<C ∧ ∀ y : Row4,(latePerturbationAction r m y (0,0))^2≤
      C*lyapunovEnergy (physicalMassSq r m) y := by
  have hC := latePerturbationAction_continuous r m
  have hg : Continuous (fun y => (latePerturbationAction r m y (0,0))^2) := by fun_prop
  have hs : QuadraticScaling (fun y => (latePerturbationAction r m y (0,0))^2) := by
    intro c y
    change (latePerturbationAction r m (c • y) (0,0))^2=_
    rw [latePerturbationAction_smul]
    simp only [Pi.smul_apply,smul_eq_mul]
    ring
  obtain ⟨C,hC,hbound⟩ := quadratic_energy_domination _ _
    (lyapunovEnergy_continuous _) (lyapunovEnergy_scaling _)
    (lyapunovEnergy_positive _ (physicalMassSq_pos r m hr)) hg hs
  exact ⟨C,hC,fun y => (le_abs_self _).trans (hbound y)⟩

/-- Every solution approaches a center vector. The stable limit is zero,
including the entropy repeated-root case. -/
theorem late_solution_center_limit (r m : ℝ) (hr : r ≠ 0) (y : ℝ → Row4)
    (hy : LatePerturbedSolution r m y) :
    ∃ c : ℝ,Tendsto y atTop (𝓝 (packRow c 0 0 0)) := by
  obtain ⟨⟨H,hH,hbound⟩,hE⟩ := late_solution_energy_bounds r m hr y hy
  obtain ⟨C,hC,hforcing⟩ := late_center_forcing_bound r m hr
  let f := fun t => y t (0,0)
  let fp := fun t => Real.exp (-2*t)*latePerturbationAction r m (y t) (0,0)
  have hd (t : ℝ) (ht : 0≤t) : HasDerivAt f (fp t) t := by
    have h := hasDerivAt_pi.mp (hy t ht) (0,0)
    simpa [f,fp,lateDecoupledAction,packRow] using h
  have hforce (t : ℝ) (ht : 0≤t) : |latePerturbationAction r m (y t) (0,0)|≤Real.sqrt (C*H) := by
    apply (Real.le_sqrt (abs_nonneg _) (mul_nonneg hC.le hH.le)).mpr
    rw [sq_abs]
    exact (hforcing (y t)).trans (mul_le_mul_of_nonneg_left (hbound t ht) hC.le)
  have hcont : ContinuousOn fp (Ioi (0 : ℝ)) := by
    have hycont : ContinuousOn y (Ioi (0 : ℝ)) := fun t ht => (hy t ht.le).continuousAt.continuousWithinAt
    have hpcont := (latePerturbationAction_continuous r m).comp_continuousOn hycont
    dsimp [fp]
    fun_prop
  have hi : IntegrableOn fp (Ioi (0 : ℝ)) := by
    have hm := (integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ)<0) 0).mul_const (Real.sqrt (C*H))
    apply hm.mono' (hcont.aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    dsimp [fp]
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (hforce t ht.le) (Real.exp_pos _).le
  have hc := tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi (a := (0 : ℝ)) (fun t ht => hd t ht.le) hi
  obtain ⟨_,hst⟩ := late_solution_vector_bounds r m hr y hy
  refine ⟨limUnder atTop f,?_⟩
  apply tendsto_pi_nhds.mpr
  rintro ⟨i,j⟩
  fin_cases i <;> fin_cases j
  · exact hc
  · have h := tendsto_pi_nhds.mp hst (0,1)
    simpa [stablePart,packRow] using h
  · have h := tendsto_pi_nhds.mp hst (1,0)
    simpa [stablePart,packRow] using h
  · have h := tendsto_pi_nhds.mp hst (1,1)
    simpa [stablePart,packRow] using h

end Inflation.Modulation

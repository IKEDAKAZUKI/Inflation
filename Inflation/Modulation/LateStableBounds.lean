import Inflation.Modulation.LateCoordinates
import Inflation.Modulation.ScalarEnergyDecay
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Energy estimates for the same physical late-time equation. All bounds
are derived from its explicit positive quadratic form and integrable forcing. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Modulation
open Set Filter Topology MeasureTheory Features

def stablePart (y : Row4) : Row4 := packRow 0 (y (0,1)) (y (1,0)) (y (1,1))

theorem stablePart_energy (M : ℝ) (y : Row4) :
    lyapunovEnergy M (stablePart y)=stableEnergy M y := by
  simp [lyapunovEnergy,stableEnergy,stablePart,packRow]

theorem stablePart_norm_le (y : Row4) : ‖stablePart y‖^2≤ stableDissipation y := by
  have hQ : 0≤ stableDissipation y := by unfold stableDissipation;positivity
  have hnorm : ‖stablePart y‖≤Real.sqrt (stableDissipation y) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    rintro ⟨i,j⟩
    fin_cases i <;> fin_cases j <;> simp only [stablePart,packRow,Real.norm_eq_abs]
    all_goals try positivity
    all_goals apply (Real.le_sqrt (abs_nonneg _) hQ).mpr
    all_goals simp only [sq_abs]
    all_goals dsimp [stableDissipation]
    all_goals nlinarith [sq_nonneg (y (0,1)),sq_nonneg (y (1,0)),sq_nonneg (y (1,1))]
  have hs := Real.sq_sqrt hQ
  nlinarith [norm_nonneg (stablePart y),Real.sqrt_nonneg (stableDissipation y)]

theorem stableEnergy_dissipation_bound (M : ℝ) (hM : 0<M) :
    ∃ a : ℝ,0<a ∧ a<2 ∧ ∀ y : Row4,a*stableEnergy M y≤ stableDissipation y := by
  obtain ⟨c,b,hc,hb,hbound⟩ := quadratic_norm_comparison (lyapunovEnergy M)
    (lyapunovEnergy_continuous M) (lyapunovEnergy_scaling M) (lyapunovEnergy_positive M hM)
  refine ⟨1/(b+1),by positivity,by have hi : 1/(b+1)<1 := (div_lt_one (by linarith)).mpr (by linarith);linarith,?_⟩
  intro y
  have he : stableEnergy M y≤b*stableDissipation y := by
    rw [← stablePart_energy M y]
    exact (hbound (stablePart y)).2.trans (mul_le_mul_of_nonneg_left (stablePart_norm_le y) hb.le)
  have hQ : 0≤ stableDissipation y := by unfold stableDissipation;positivity
  have hcoef : (1/(b+1))*b≤1 := by
    rw [one_div,mul_comm,← div_eq_mul_inv]
    exact (div_le_one (by linarith)).mpr (by linarith)
  calc
    _ ≤ (1/(b+1))*(b*stableDissipation y) := mul_le_mul_of_nonneg_left he (by positivity)
    _ ≤ stableDissipation y := by nlinarith

theorem perturbation_quadratic_bounds (r m : ℝ) (hr : r ≠ 0) :
    ∃ C : ℝ,0<C ∧ ∀ y : Row4,
      |lyapunovSlope (physicalMassSq r m) y (latePerturbationAction r m y)|≤C*lyapunovEnergy (physicalMassSq r m) y ∧
      |stableSlope (physicalMassSq r m) y (latePerturbationAction r m y)|≤C*lyapunovEnergy (physicalMassSq r m) y := by
  have hM := physicalMassSq_pos r m hr
  have hc1 : Continuous (fun y => lyapunovSlope (physicalMassSq r m) y (latePerturbationAction r m y)) := by
    have hP := latePerturbationAction_continuous r m
    unfold lyapunovSlope stableSlope
    fun_prop
  have hc2 : Continuous (fun y => stableSlope (physicalMassSq r m) y (latePerturbationAction r m y)) := by
    have hP := latePerturbationAction_continuous r m
    unfold stableSlope
    fun_prop
  have hs1 : QuadraticScaling (fun y => lyapunovSlope (physicalMassSq r m) y (latePerturbationAction r m y)) := by
    intro c y
    change lyapunovSlope _ (c • y) (latePerturbationAction r m (c • y))=_
    rw [latePerturbationAction_smul]
    simp only [lyapunovSlope,stableSlope,Pi.smul_apply,smul_eq_mul]
    ring
  have hs2 : QuadraticScaling (fun y => stableSlope (physicalMassSq r m) y (latePerturbationAction r m y)) := by
    intro c y
    change stableSlope _ (c • y) (latePerturbationAction r m (c • y))=_
    rw [latePerturbationAction_smul]
    simp only [stableSlope,Pi.smul_apply,smul_eq_mul]
    ring
  obtain ⟨C1,hC1,hb1⟩ := quadratic_energy_domination _ _
    (lyapunovEnergy_continuous _) (lyapunovEnergy_scaling _) (lyapunovEnergy_positive _ hM) hc1 hs1
  obtain ⟨C2,hC2,hb2⟩ := quadratic_energy_domination _ _
    (lyapunovEnergy_continuous _) (lyapunovEnergy_scaling _) (lyapunovEnergy_positive _ hM) hc2 hs2
  refine ⟨C1+C2,add_pos hC1 hC2,?_⟩
  intro y
  have hH : 0≤lyapunovEnergy (physicalMassSq r m) y := by
    unfold lyapunovEnergy
    exact add_nonneg (sq_nonneg _) (stableEnergy_nonneg _ hM y)
  constructor
  · exact (hb1 y).trans (by nlinarith)
  · exact (hb2 y).trans (by nlinarith)

def LatePerturbedSolution (r m : ℝ) (y : ℝ → Row4) : Prop :=
  ∀ t≥0,HasDerivAt y
    (lateDecoupledAction (physicalMassSq r m) (y t)+
      Real.exp (-2*t) • latePerturbationAction r m (y t)) t

/-- Boundedness and decay are conclusions for every solution of this actual
finite-dimensional system. The repeated entropy root is included. -/
theorem late_solution_energy_bounds (r m : ℝ) (hr : r ≠ 0) (y : ℝ → Row4)
    (hy : LatePerturbedSolution r m y) :
    (∃ H : ℝ,0<H ∧ ∀ t≥0,lyapunovEnergy (physicalMassSq r m) (y t)≤H) ∧
    Tendsto (fun t => stableEnergy (physicalMassSq r m) (y t)) atTop (𝓝 (0:ℝ)) := by
  let M := physicalMassSq r m
  have hM : 0<M := physicalMassSq_pos r m hr
  let V := fun t => lateDecoupledAction M (y t)+Real.exp (-2*t) • latePerturbationAction r m (y t)
  let H := fun t => lyapunovEnergy M (y t)
  let Hp := fun t => lyapunovSlope M (y t) (V t)
  let E := fun t => stableEnergy M (y t)
  let Ep := fun t => stableSlope M (y t) (V t)
  have hHd := fun t ht => lyapunovEnergy_hasDerivAt M y (V t) t (hy t ht)
  have hEd := fun t ht => stableEnergy_hasDerivAt M y (V t) t (hy t ht)
  have hH0 (t : ℝ) : 0≤H t := add_nonneg (sq_nonneg _) (stableEnergy_nonneg M hM (y t))
  obtain ⟨C,hC,hpert⟩ := perturbation_quadratic_bounds r m hr
  have hineqH (t : ℝ) (_ht : 0≤t) : Hp t≤C*Real.exp (-2*t)*H t := by
    dsimp [Hp,V]
    rw [lyapunovSlope_linear,total_energy_dissipation M hM]
    have hb := (le_abs_self _).trans (hpert (y t)).1
    have hQ : 0≤ stableDissipation (y t) := by unfold stableDissipation;positivity
    dsimp [H,M]
    nlinarith [Real.exp_pos (-2*t)]
  have hbound := scalar_integrable_growth_bound H Hp C hC.le hHd (fun t _ => hH0 t) hineqH
  let bound := H 0*Real.exp (C/2)+1
  have hB : 0<bound := by dsimp [bound];nlinarith [hH0 0,Real.exp_pos (C/2)]
  have hb (t : ℝ) (ht : 0≤t) : H t≤bound := by have hh:=hbound t ht;dsimp [bound];linarith
  refine ⟨⟨bound,hB,hb⟩,?_⟩
  obtain ⟨a,ha,ha2,hdecay⟩ := stableEnergy_dissipation_bound M hM
  apply scalar_stable_energy_tendsto E Ep a (C*bound) ha ha2 (mul_nonneg hC.le hB.le) hEd
    (fun t _ => stableEnergy_nonneg M hM (y t))
  intro t ht
  dsimp [Ep,V]
  rw [stableSlope_linear,stable_energy_dissipation M hM]
  have he := hdecay (y t)
  have hp := (le_abs_self _).trans (hpert (y t)).2
  have hh := hb t ht
  dsimp [E,H,M] at *
  have hcBound := mul_le_mul_of_nonneg_left hh hC.le
  have hpBound := mul_le_mul_of_nonneg_left (hp.trans hcBound) (Real.exp_pos (-2*t)).le
  nlinarith

end Inflation.Modulation

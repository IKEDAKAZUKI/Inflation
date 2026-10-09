import Inflation.Analysis.VolterraSeries
import Inflation.Analysis.VolterraHalfLine

namespace Inflation
open MeasureTheory Set Filter Topology
open scoped Matrix.Norms.L2Operator

/-- Uniqueness from the factorial bound, without a small-mass assumption. -/
theorem volterra_integral_solution_unique (L : ℝ → Mat4) (hL : Integrable L)
    (Z W : MatrixBCF)
    (hZ : ∀ x, Z x = 1 - ∫ u in Ioi x, L u * Z u)
    (hW : ∀ x, W x = 1 - ∫ u in Ioi x, L u * W u) : Z = W := by
  let e := BoundedContinuousFunction.const ℝ (1 : Mat4)
  have hz : Z = e - volterraCLM L hL Z := by ext1 x; exact hZ x
  have hw : W = e - volterraCLM L hL W := by ext1 x; exact hW x
  let D := Z - W
  have hd : D = -volterraCLM L hL D := by
    change Z - W = -volterraCLM L hL (Z - W)
    rw [map_sub]
    calc
      Z - W = (e - volterraCLM L hL Z) - (e - volterraCLM L hL W) := congrArg₂ (· - ·) hz hw
      _ = _ := by abel
  have hi : ∀ n, volterraIter L hL n D = D := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simpa only [volterraIter, ih] using hd.symm
  have ht := ((Real.summable_pow_div_factorial (volterraMass L)).mul_right ‖D‖).tendsto_atTop_zero
  have hb : ∀ n, ‖D‖ ≤ volterraMass L ^ n / (n.factorial : ℝ) * ‖D‖ := by
    intro n
    simpa only [hi n] using volterraIter_norm L hL D n
  have hn : ‖D‖ ≤ 0 := ge_of_tendsto ht (Eventually.of_forall hb)
  have hd0 : D = 0 := norm_eq_zero.mp (le_antisymm hn (norm_nonneg D))
  exact sub_eq_zero.mp hd0

/-- Constructed normalized solution, including the sharp variable-tail bound. -/
theorem volterra_normalized_exists_unique (L : ℝ → Mat4) (hL : Integrable L) :
    ∃! Z : MatrixBCF,
      (∀ x, Z x = 1 - ∫ u in Ioi x, L u * Z u) ∧
      Tendsto (fun x => Z x) atTop (𝓝 (1 : Mat4)) ∧
      (∀ x, ‖Z x - 1‖ ≤ Real.exp (volterraTail L x) - 1) := by
  refine ⟨volterraSeries L hL, ?_, ?_⟩
  · exact ⟨volterraSeries_equation L hL,
      volterra_solution_tendsto_one hL _ (volterraSeries_equation L hL),
      volterraSeries_sharp_tail L hL⟩
  · intro W hW
    exact volterra_integral_solution_unique L hL W _ hW.1 (volterraSeries_equation L hL)

/-- Zero extension constructs a solution on the full requested half-line. -/
noncomputable def normalizedHalfLineSolution (a : ℝ) (L : ℝ → Mat4)
    (hL : IntegrableOn L (Ioi a)) : MatrixBCF :=
  volterraSeries (volterraCutoff a L) (volterraCutoff_integrable hL)

theorem normalizedHalfLine_equation {a : ℝ} {L : ℝ → Mat4}
    (hL : IntegrableOn L (Ioi a)) :
    ∀ x ≥ a, normalizedHalfLineSolution a L hL x =
      1 - ∫ u in Ioi x, L u * normalizedHalfLineSolution a L hL u :=
  volterraCutoff_equation_on_domain _ (volterraSeries_equation _ _)

theorem normalizedHalfLine_tendsto {a : ℝ} {L : ℝ → Mat4}
    (hL : IntegrableOn L (Ioi a)) :
    Tendsto (fun x => normalizedHalfLineSolution a L hL x) atTop (𝓝 (1 : Mat4)) :=
  volterra_solution_tendsto_one (volterraCutoff_integrable hL) _ (volterraSeries_equation _ _)

theorem normalizedHalfLine_sharp_tail {a : ℝ} {L : ℝ → Mat4}
    (hL : IntegrableOn L (Ioi a)) {x : ℝ} (hx : a ≤ x) :
    ‖normalizedHalfLineSolution a L hL x - 1‖ ≤
      Real.exp (∫ u in Ioi x, ‖L u‖) - 1 := by
  have h := volterraSeries_sharp_tail (volterraCutoff a L) (volterraCutoff_integrable hL) x
  rwa [volterraCutoff_tail hx] at h

/-- Derivative of a genuine integrable tail on its open domain. -/
theorem integrable_matrix_tail_hasDerivAt {f : ℝ → Mat4} (hf : Integrable f)
    {a x : ℝ} (hc : ContinuousOn f (Ioi a)) (hx : a < x) :
    HasDerivAt (fun y => ∫ u in Ioi y, f u) (-f x) x := by
  have he : (fun y => ∫ u in Ioi y, f u) =
      (fun y => (∫ u in Ioi (0 : ℝ), f u) - ∫ u in (0 : ℝ)..y, f u) := by
    funext y
    have h := intervalIntegral.integral_interval_add_Ioi
      (hf.integrableOn (s := Ioi (0 : ℝ))) (hf.integrableOn (s := Ioi y))
    apply eq_sub_iff_add_eq.mpr
    simpa only [add_comm] using h
  rw [he]
  have hi := intervalIntegral.integral_hasDerivAt_right (a := (0 : ℝ)) hf.intervalIntegrable
    (hc.stronglyMeasurableAtFilter isOpen_Ioi x hx)
    (hc.continuousAt (isOpen_Ioi.mem_nhds hx))
  convert! (hasDerivAt_const x (∫ u in Ioi (0 : ℝ), f u)).sub hi using 1 <;> simp

/-- The constructed integral solution satisfies the actual ODE. Continuity
is needed for this classical derivative, not for existence of the solution. -/
theorem normalizedHalfLine_hasDerivAt {a : ℝ} {L : ℝ → Mat4}
    (hL : IntegrableOn L (Ioi a)) (hc : ContinuousOn L (Ioi a))
    {x : ℝ} (hx : a < x) :
    HasDerivAt (fun y => normalizedHalfLineSolution a L hL y)
      (L x * normalizedHalfLineSolution a L hL x) x := by
  let Z := normalizedHalfLineSolution a L hL
  have hp : Integrable (fun u => volterraCutoff a L u * Z u) :=
    volterra_product_integrable (volterraCutoff_integrable hL) Z
  have hc' : ContinuousOn (fun u => volterraCutoff a L u * Z u) (Ioi a) := by
    apply (hc.mul Z.continuous.continuousOn).congr
    intro u hu
    simp [volterraCutoff, hu]
  have ht := integrable_matrix_tail_hasDerivAt hp hc' hx
  have hd := (hasDerivAt_const x (1 : Mat4)).sub ht
  have he : (fun y => (1 : Mat4) - ∫ u in Ioi y, volterraCutoff a L u * Z u) =
      (fun y => Z y) := funext (fun y => (volterraSeries_equation _ _ y).symm)
  change HasDerivAt (fun y => (1 : Mat4) - ∫ u in Ioi y, volterraCutoff a L u * Z u)
    (0 - -(volterraCutoff a L x * Z x)) x at hd
  rw [he] at hd
  simpa [volterraCutoff, hx] using hd

end Inflation

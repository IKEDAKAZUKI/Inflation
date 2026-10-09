import Inflation.Analysis.VolterraOperator
import Inflation.Analysis.NearIdentityDressing

namespace Inflation
open MeasureTheory Set Filter Topology
open scoped Matrix.Norms.L2Operator

/-- An actual solution's uniform norm, derived from its integral equation. -/
theorem volterra_solution_norm_bound {L : ℝ → Mat4} (hL : Integrable L)
    (hsmall : volterraMass L < 1) (Z : MatrixBCF)
    (hZ : ∀ x, Z x = 1 - ∫ u in Ioi x, L u * Z u) :
    ‖Z‖ ≤ 1 / (1 - volterraMass L) := by
  have he : Z = volterraPicard L hL Z := by ext1 x; exact hZ x
  have hn : ‖Z‖ ≤ 1 + volterraMass L * ‖Z‖ := by
    calc
      ‖Z‖ = ‖volterraPicard L hL Z‖ := congrArg norm he
      _ ≤ ‖BoundedContinuousFunction.const ℝ (1 : Mat4)‖ + ‖volterraOperator L hL Z‖ := norm_sub_le _ _
      _ ≤ 1 + volterraMass L * ‖Z‖ := by
        exact add_le_add
          (by simpa only [norm_one] using
            (BoundedContinuousFunction.norm_const_le (α := ℝ) (1 : Mat4)))
          (volterraOperator_norm L hL Z)
  apply (le_div_iff₀ (sub_pos.mpr hsmall)).mpr
  nlinarith

/-- A variable-tail estimate, not a constant-coefficient Gronwall substitute.
The sharp exp(tail)-1 estimate is a separate proof obligation. -/
theorem volterra_solution_tail_bound {L : ℝ → Mat4} (hL : Integrable L)
    (hsmall : volterraMass L < 1) (Z : MatrixBCF)
    (hZ : ∀ x, Z x = 1 - ∫ u in Ioi x, L u * Z u) (x : ℝ) :
    ‖Z x - 1‖ ≤ volterraTail L x / (1 - volterraMass L) := by
  have he : Z x - 1 = -volterraIntegral L Z x := by rw [hZ x]; dsimp [volterraIntegral]; abel
  rw [he, norm_neg]
  calc
    _ ≤ volterraTail L x * ‖Z‖ := volterraIntegral_norm_le_tail hL Z x
    _ ≤ volterraTail L x * (1 / (1 - volterraMass L)) :=
      mul_le_mul_of_nonneg_left (volterra_solution_norm_bound hL hsmall Z hZ) (volterraTail_nonneg L x)
    _ = _ := by ring

/-- Zero extension of a half-line coefficient. This is a construction, not
an assumption of integrability outside the physical domain. -/
noncomputable def volterraCutoff (a : ℝ) (L : ℝ → Mat4) : ℝ → Mat4 := (Ioi a).indicator L

theorem volterraCutoff_integrable {a : ℝ} {L : ℝ → Mat4}
    (hL : IntegrableOn L (Ioi a)) : Integrable (volterraCutoff a L) :=
  (integrable_indicator_iff measurableSet_Ioi).mpr hL

theorem volterraCutoff_mass (a : ℝ) (L : ℝ → Mat4) :
    volterraMass (volterraCutoff a L) = ∫ u in Ioi a, ‖L u‖ := by
  unfold volterraMass volterraCutoff
  have he : (fun u => ‖(Ioi a).indicator L u‖) = (Ioi a).indicator (fun u => ‖L u‖) := by
    funext u; by_cases hu : u ∈ Ioi a <;> simp [hu]
  rw [he, integral_indicator measurableSet_Ioi]

theorem volterraCutoff_tail {a x : ℝ} (hx : a ≤ x) (L : ℝ → Mat4) :
    volterraTail (volterraCutoff a L) x = ∫ u in Ioi x, ‖L u‖ := by
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  simp [volterraCutoff, show u ∈ Ioi a from lt_of_le_of_lt hx hu]

theorem volterraCutoff_equation_on_domain {a : ℝ} {L : ℝ → Mat4} (Z : MatrixBCF)
    (hZ : ∀ x, Z x = 1 - ∫ u in Ioi x, volterraCutoff a L u * Z u) :
    ∀ x ≥ a, Z x = 1 - ∫ u in Ioi x, L u * Z u := by
  intro x hx
  rw [hZ x]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  simp [volterraCutoff, show u ∈ Ioi a from lt_of_le_of_lt hx hu]

/-- Existence on an arbitrarily far ultraviolet tail for every L1 coefficient.
The matrix solution is genuinely constructed by contraction after a cutoff.
This does not assert continuation to all earlier times or the sharp exponential estimate. -/
theorem volterra_eventual_halfLine_solution {L : ℝ → Mat4} {a : ℝ}
    (hL : IntegrableOn L (Ioi a)) :
    ∃ b ≥ a, ∃ Z : MatrixBCF,
      (∀ x ≥ b, Z x = 1 - ∫ u in Ioi x, L u * Z u) ∧
      Tendsto (fun x => Z x) atTop (𝓝 (1 : Mat4)) ∧
      (∀ x ≥ b, ‖Z x - 1‖ ≤ (4 / 3 : ℝ) * ∫ u in Ioi x, ‖L u‖) := by
  have ht : Tendsto (fun x : ℝ => ∫ u in Ioi x, ‖L u‖) atTop (𝓝 (0 : ℝ)) :=
    tendsto_integral_Ioi_zero tendsto_id
  obtain ⟨b, hba, hb⟩ := (eventually_ge_atTop a |>.and
    (ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1 / 4)))).exists
  have hbi : IntegrableOn L (Ioi b) := hL.mono_set (Ioi_subset_Ioi hba)
  have hLi := volterraCutoff_integrable hbi
  have hm : volterraMass (volterraCutoff b L) < (1 / 4 : ℝ) := by rw [volterraCutoff_mass]; exact hb
  obtain ⟨Z, hZ, hnorm⟩ := volterra_small_mass_normalized (volterraCutoff b L) hLi (by linarith)
  refine ⟨b, hba, Z, volterraCutoff_equation_on_domain Z hZ, hnorm, ?_⟩
  intro x hx
  have hh := volterra_solution_tail_bound hLi (by linarith) Z hZ x
  rw [volterraCutoff_tail hx] at hh
  apply hh.trans
  have hnon : 0 ≤ ∫ u in Ioi x, ‖L u‖ := integral_nonneg (fun _ => norm_nonneg _)
  apply (div_le_iff₀ (by linarith : 0 < 1 - volterraMass (volterraCutoff b L))).mpr
  nlinarith [mul_nonneg hnon (show 0 ≤ (1/4:ℝ) - volterraMass (volterraCutoff b L) by linarith)]

end Inflation

import Inflation.Symplectic.InverseBounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting

namespace Inflation
open MeasureTheory Set Filter Topology
open scoped Matrix.Norms.L2Operator

abbrev MatrixBCF := BoundedContinuousFunction ℝ Mat4

/-- The mass and variable tail of the actual coefficient norm. -/
noncomputable def volterraMass (L : ℝ → Mat4) : ℝ := ∫ u, ‖L u‖
noncomputable def volterraTail (L : ℝ → Mat4) (x : ℝ) : ℝ := ∫ u in Ioi x, ‖L u‖

lemma volterraMass_nonneg (L : ℝ → Mat4) : 0 ≤ volterraMass L := integral_nonneg (fun _ => norm_nonneg _)
lemma volterraTail_nonneg (L : ℝ → Mat4) (x : ℝ) : 0 ≤ volterraTail L x := integral_nonneg (fun _ => norm_nonneg _)
lemma volterraTail_le_mass {L : ℝ → Mat4} (hL : Integrable L) (x : ℝ) :
    volterraTail L x ≤ volterraMass L :=
  setIntegral_le_integral hL.norm (Eventually.of_forall (fun _ => norm_nonneg _))

/-- A genuine integrable matrix coefficient times a bounded continuous matrix. -/
theorem volterra_product_integrable {L : ℝ → Mat4} (hL : Integrable L) (f : MatrixBCF) :
    Integrable (fun u => L u * f u) :=
  hL.mul_bdd f.continuous.aestronglyMeasurable
    (Eventually.of_forall (fun u => f.norm_coe_le_norm u))

/-- Continuity of the tail primitive uses integrability, not differentiability
of the coefficient. Thus measurable L1 coefficients are allowed. -/
theorem integrable_tail_continuous {f : ℝ → Mat4} (hf : Integrable f) :
    Continuous (fun x => ∫ u in Ioi x, f u) := by
  have he : (fun x => ∫ u in Ioi x, f u) =
      (fun x => (∫ u in Ioi (0 : ℝ), f u) - ∫ u in (0 : ℝ)..x, f u) := by
    funext x
    have h := intervalIntegral.integral_interval_add_Ioi
      (hf.integrableOn (s := Ioi (0 : ℝ))) (hf.integrableOn (s := Ioi x))
    apply eq_sub_iff_add_eq.mpr
    calc
      _ = (∫ u in (0 : ℝ)..x, f u) + ∫ u in Ioi x, f u := by abel
      _ = ∫ u in Ioi (0 : ℝ), f u := h
  rw [he]
  exact continuous_const.sub (hf.continuous_primitive 0)

noncomputable def volterraIntegral (L : ℝ → Mat4) (f : MatrixBCF) (x : ℝ) : Mat4 :=
  ∫ u in Ioi x, L u * f u

theorem volterraIntegral_norm_le_tail {L : ℝ → Mat4}
    (hL : Integrable L) (f : MatrixBCF) (x : ℝ) :
    ‖volterraIntegral L f x‖ ≤ volterraTail L x * ‖f‖ := by
  unfold volterraIntegral volterraTail
  calc
    _ ≤ ∫ u in Ioi x, ‖L u * f u‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ u in Ioi x, ‖L u‖ * ‖f‖ := by
      apply integral_mono ((volterra_product_integrable hL f).norm.integrableOn)
        ((hL.norm.mul_const ‖f‖).integrableOn)
      intro u
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (f.norm_coe_le_norm u) (norm_nonneg _))
    _ = (∫ u in Ioi x, ‖L u‖) * ‖f‖ := integral_mul_const _ _

theorem volterraIntegral_norm_le_mass {L : ℝ → Mat4}
    (hL : Integrable L) (f : MatrixBCF) (x : ℝ) :
    ‖volterraIntegral L f x‖ ≤ volterraMass L * ‖f‖ :=
  (volterraIntegral_norm_le_tail hL f x).trans
    (mul_le_mul_of_nonneg_right (volterraTail_le_mass hL x) (norm_nonneg _))

/-- The actual tail integral as an element of the complete uniform-norm space. -/
noncomputable def volterraOperator (L : ℝ → Mat4) (hL : Integrable L) (f : MatrixBCF) : MatrixBCF :=
  BoundedContinuousFunction.mkOfBound
    ⟨volterraIntegral L f, integrable_tail_continuous (volterra_product_integrable hL f)⟩
    (2 * (volterraMass L * ‖f‖))
    (BoundedContinuousFunction.dist_le_two_norm' (volterraIntegral_norm_le_mass hL f))

@[simp] theorem volterraOperator_apply (L : ℝ → Mat4) (hL : Integrable L) (f : MatrixBCF) (x : ℝ) :
    volterraOperator L hL f x = ∫ u in Ioi x, L u * f u := rfl

theorem volterraOperator_sub (L : ℝ → Mat4) (hL : Integrable L) (f g : MatrixBCF) :
    volterraOperator L hL (f - g) = volterraOperator L hL f - volterraOperator L hL g := by
  ext1 x
  change (∫ u in Ioi x, L u * (f u - g u)) = (∫ u in Ioi x, L u * f u) - ∫ u in Ioi x, L u * g u
  simp_rw [mul_sub]
  exact integral_sub (volterra_product_integrable hL f).integrableOn (volterra_product_integrable hL g).integrableOn

theorem volterraOperator_norm (L : ℝ → Mat4) (hL : Integrable L) (f : MatrixBCF) :
    ‖volterraOperator L hL f‖ ≤ volterraMass L * ‖f‖ := by
  apply (BoundedContinuousFunction.norm_le (mul_nonneg (volterraMass_nonneg L) (norm_nonneg f))).mpr
  exact volterraIntegral_norm_le_mass hL f

noncomputable def volterraPicard (L : ℝ → Mat4) (hL : Integrable L) (f : MatrixBCF) : MatrixBCF :=
  BoundedContinuousFunction.const ℝ (1 : Mat4) - volterraOperator L hL f

theorem volterraPicard_contracting (L : ℝ → Mat4) (hL : Integrable L) (hsmall : volterraMass L < 1) :
    ContractingWith ⟨volterraMass L, volterraMass_nonneg L⟩ (volterraPicard L hL) := by
  refine ⟨hsmall, LipschitzWith.of_dist_le_mul (fun f g => ?_)⟩
  change dist (volterraPicard L hL f) (volterraPicard L hL g) ≤ volterraMass L * dist f g
  rw [dist_eq_norm, dist_eq_norm]
  have he : volterraPicard L hL f - volterraPicard L hL g = -volterraOperator L hL (f - g) := by
    rw [volterraOperator_sub]
    unfold volterraPicard
    abel
  rw [he, norm_neg]
  exact volterraOperator_norm L hL (f - g)

/-- An actual normalized solution on a sufficiently small L1 tail, constructed
by contraction of its integral operator. This theorem does not yet claim the
sharp exponential tail bound or continuation to an earlier final time. -/
theorem volterra_small_mass_exists_unique (L : ℝ → Mat4) (hL : Integrable L)
    (hsmall : volterraMass L < 1) :
    ∃! Z : MatrixBCF, ∀ x : ℝ, Z x = 1 - ∫ u in Ioi x, L u * Z u := by
  have hc := volterraPicard_contracting L hL hsmall
  refine ⟨hc.fixedPoint (volterraPicard L hL), ?_, ?_⟩
  · intro x
    have hh := congrArg (fun f : MatrixBCF => f x) hc.fixedPoint_isFixedPt
    exact hh.symm
  · intro Z hZ
    apply hc.fixedPoint_unique
    ext1 x
    exact (hZ x).symm

/-- Every bounded continuous integral solution is normalized at infinity. -/
theorem volterra_solution_tendsto_one {L : ℝ → Mat4} (_hL : Integrable L) (Z : MatrixBCF)
    (hZ : ∀ x, Z x = 1 - ∫ u in Ioi x, L u * Z u) :
    Tendsto (fun x => Z x) atTop (𝓝 (1 : Mat4)) := by
  have htail : Tendsto (fun x : ℝ => ∫ u in Ioi x, L u * Z u) atTop (𝓝 (0 : Mat4)) :=
    tendsto_integral_Ioi_zero tendsto_id
  have h1 : Tendsto (fun _ : ℝ => (1 : Mat4)) atTop (𝓝 (1 : Mat4)) := tendsto_const_nhds
  have hh := h1.sub htail
  simpa only [sub_zero, ← hZ] using hh

/-- The coefficient norm integral is finite because hL is part of the
constructed solution's theorem, not inferred from a default integral value. -/
theorem volterra_small_mass_normalized (L : ℝ → Mat4) (hL : Integrable L)
    (hsmall : volterraMass L < 1) :
    ∃ Z : MatrixBCF,
      (∀ x, Z x = 1 - ∫ u in Ioi x, L u * Z u) ∧
      Tendsto (fun x => Z x) atTop (𝓝 (1 : Mat4)) := by
  obtain ⟨Z, hZ, _⟩ := volterra_small_mass_exists_unique L hL hsmall
  exact ⟨Z, hZ, volterra_solution_tendsto_one hL Z hZ⟩

end Inflation

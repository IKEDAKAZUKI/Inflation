import Mukanov.Bosonic.ExponentialVectors
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-! Totality of the original coefficient exponential family is PROVED,
using scalar power-series uniqueness. This is not a totality field. -/
noncomputable section
namespace Mukanov.Bosonic
open Filter Topology InnerProductSpace
open scoped ENNReal NNReal

/-- Vanishing against every actual exponential vector forces every Fock
coefficient to vanish. Radius one suffices for the uniqueness argument. -/
theorem eq_zero_of_inner_exponential_vector (x : FockSpace ℕ)
    (hx : ∀ z : ℂ, inner ℂ x (exponentialVector z) = 0) : x = 0 := by
  let c : ℕ → ℂ := fun m => star (x m) / (Real.sqrt (m.factorial : ℝ) : ℂ)
  let p := FormalMultilinearSeries.ofScalars ℂ c
  have hc : ∀ m, ‖c m‖ ≤ ‖x‖ := by
    intro m
    have hf : (1 : ℝ) ≤ m.factorial := by exact_mod_cast Nat.factorial_pos m
    have hs : (1 : ℝ) ≤ Real.sqrt (m.factorial : ℝ) := by
      have := Real.sq_sqrt (Nat.cast_nonneg m.factorial : (0:ℝ) ≤ m.factorial)
      nlinarith [Real.sqrt_nonneg (m.factorial : ℝ)]
    calc
      ‖c m‖ = ‖x m‖ / Real.sqrt (m.factorial : ℝ) := by
        simp [c, norm_div, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _)]
      _ ≤ ‖x m‖ := div_le_self (norm_nonneg _) hs
      _ ≤ ‖x‖ := lp.norm_apply_le_norm (by norm_num) x m
  have hp : HasFPowerSeriesOnBall (0 : ℂ → ℂ) p 0 1 := by
    refine ⟨?_, by norm_num, ?_⟩
    · have h := p.le_radius_of_bound ‖x‖ (r := (1:ℝ≥0)) (fun m => by
        simpa only [p, FormalMultilinearSeries.ofScalars_norm, NNReal.coe_one,
          one_pow, mul_one] using hc m)
      simpa using h
    · intro z _
      have h := (innerSL ℂ x).hasSum (exponential_vector_hasSum z)
      simp only [innerSL_apply_apply, inner_smul_right, inner_ket, hx z] at h
      change HasSum _ 0
      apply h.congr_fun
      intro m
      simp only [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul,
        map_smul, innerSL_apply_apply, inner_ket, exponentialCoefficient, c]
      ring
  have hpzero : p = 0 := hp.hasFPowerSeriesAt.eq_zero
  have czero : c = 0 := (FormalMultilinearSeries.ofScalars_series_eq_zero ℂ).mp hpzero
  apply lp.ext
  funext m
  have hcm : c m = 0 := congrFun czero m
  have hden : (Real.sqrt (m.factorial : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by exact_mod_cast Nat.factorial_pos m)).ne'
  have hz : star (x m) = 0 := (div_eq_zero_iff.mp hcm).resolve_right hden
  simpa using congrArg star hz

/-- The concrete coherent family spans a dense subspace of the SAME Fock space. -/
theorem exponential_vector_total :
    (Submodule.span ℂ (Set.range exponentialVector)).topologicalClosure = ⊤ := by
  let K := Submodule.span ℂ (Set.range exponentialVector)
  have ho : Kᗮ = ⊥ := by
    apply le_antisymm
    · intro x hx
      change x = 0
      apply eq_zero_of_inner_exponential_vector
      intro z
      exact Submodule.inner_left_of_mem_orthogonal
        (Submodule.subset_span (Set.mem_range_self z)) hx
    · exact bot_le
  rw [← Submodule.orthogonal_orthogonal_eq_closure, ho, Submodule.bot_orthogonal_eq_top]

end Mukanov.Bosonic

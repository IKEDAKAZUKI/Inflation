import Inflation.Bosonic.FockTrace
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

section


/-! Actual exponential vectors in the original coefficient Fock space.
Membership, kernel and convergence are proved from the exponential series;
no abstract coherent-family or totality assumption is introduced. -/
noncomputable section
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace
open scoped ENNReal

/-- The coefficient in the SAME photon-number basis used by pureLoss. -/
def exponentialCoefficient (z : ℂ) (m : ℕ) : ℂ :=
  z^m / (Real.sqrt (m.factorial : ℝ) : ℂ)

lemma exponential_coefficient_norm_sq (z : ℂ) (m : ℕ) :
    ‖exponentialCoefficient z m‖^2 = (‖z‖^2)^m / (m.factorial : ℝ) := by
  rw [exponentialCoefficient, norm_div, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), div_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [← pow_mul, ← pow_mul, Nat.mul_comm m 2]

lemma exponential_coefficient_square_sum (z : ℂ) :
    HasSum (fun m => ‖exponentialCoefficient z m‖^2) (Real.exp (‖z‖^2)) := by
  simp only [exponential_coefficient_norm_sq, Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp _

/-- Infinite-support vectors, not cutoffs or finite-dimensional substitutes. -/
def exponentialVector (z : ℂ) : FockSpace ℕ :=
  ⟨exponentialCoefficient z, memℓp_gen (by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (exponential_coefficient_square_sum z).summable)⟩

@[simp] theorem exponential_vector_apply (z : ℂ) (m : ℕ) :
    exponentialVector z m = exponentialCoefficient z m := rfl

/-- The basis expansion converges in Hilbert norm. -/
theorem exponential_vector_hasSum (z : ℂ) :
    HasSum (fun m => exponentialCoefficient z m • (ket m : FockSpace ℕ))
      (exponentialVector z) := by
  have h := (fockBasis ℕ).hasSum_repr (exponentialVector z)
  simp only [HilbertBasis.repr_apply_apply] at h
  change HasSum (fun m => inner ℂ (ket m) (exponentialVector z) • ket m) _ at h
  simpa only [ket_inner, exponential_vector_apply] using h

lemma exponential_coefficient_product (w z : ℂ) (m : ℕ) :
    star (exponentialCoefficient w m) * exponentialCoefficient z m =
      (star w * z)^m / (m.factorial : ℂ) := by
  have hs : (Real.sqrt (m.factorial : ℝ) : ℂ)^2 = (m.factorial : ℂ) := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg m.factorial : (0:ℝ) ≤ m.factorial)
  simp only [exponentialCoefficient, star_div₀, star_pow, Complex.star_def,
    Complex.conj_ofReal, div_mul_div_comm, ← mul_pow, ← sq, hs]

/-- The coherent kernel is DERIVED for the actual coefficient vectors. -/
theorem exponential_vector_inner (w z : ℂ) :
    inner ℂ (exponentialVector w) (exponentialVector z) = Complex.exp (star w * z) := by
  rw [lp.inner_eq_tsum]
  calc
    _ = ∑' m, (star w * z)^m / (m.factorial : ℂ) := by
      apply tsum_congr
      intro m
      simp only [RCLike.inner_apply, exponential_vector_apply]
      exact (mul_comm _ _).trans (exponential_coefficient_product w z m)
    _ = Complex.exp (star w*z) := by
      rw [Complex.exp_eq_exp_ℂ]
      exact (NormedSpace.expSeries_div_hasSum_exp (star w*z)).tsum_eq

/-- Exact square norm, with no normalization or nonzero-amplitude condition. -/
theorem exponential_vector_norm_sq (z : ℂ) :
    ‖exponentialVector z‖^2 = Real.exp (‖z‖^2) := by
  have h := lp.hasSum_norm (by norm_num : 0 < (2:ℝ≥0∞).toReal) (exponentialVector z)
  have he := h.unique (by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, exponential_vector_apply] using
      exponential_coefficient_square_sum z)
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using he

@[simp] theorem exponential_vector_zero : exponentialVector 0 = (ket 0 : FockSpace ℕ) := by
  apply lp.ext
  funext m
  cases m with
  | zero => simp [exponentialCoefficient]
  | succ m => simp [exponentialCoefficient]

end Inflation.Bosonic

end

end

section


/-! Totality of the original coefficient exponential family is PROVED,
using scalar power-series uniqueness. This is not a totality field. -/
noncomputable section
namespace Inflation.Bosonic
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

end Inflation.Bosonic

end

end

import Inflation.Analysis.VolterraOperator
import Inflation.Analysis.VolterraScalar
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Group.InfiniteSum

namespace Inflation
open MeasureTheory Set Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable def volterraCLM (L : ℝ → Mat4) (hL : Integrable L) : MatrixBCF →L[ℝ] MatrixBCF :=
  LinearMap.mkContinuous
    { toFun := volterraOperator L hL
      map_add' := by
        intro f g
        ext1 x
        change (∫ u in Ioi x, L u * (f u + g u)) =
          (∫ u in Ioi x, L u * f u) + ∫ u in Ioi x, L u * g u
        simp_rw [mul_add]
        exact integral_add (volterra_product_integrable hL f).integrableOn (volterra_product_integrable hL g).integrableOn
      map_smul' := by
        intro c f
        ext1 x
        change (∫ u in Ioi x, L u * (c • f u)) = c • ∫ u in Ioi x, L u * f u
        simp_rw [Matrix.mul_smul]
        exact integral_smul c _ }
    (volterraMass L) (volterraOperator_norm L hL)

@[simp] lemma volterraCLM_apply (L : ℝ → Mat4) (hL : Integrable L) (f : MatrixBCF) :
    volterraCLM L hL f = volterraOperator L hL f := rfl

noncomputable def volterraIter (L : ℝ → Mat4) (hL : Integrable L) : ℕ → MatrixBCF → MatrixBCF
  | 0, f => f
  | n+1, f => -volterraCLM L hL (volterraIter L hL n f)

/-- Noncommutative ordered Volterra integrals retain their matrix order;
the scalar absolute-continuity recurrence yields the factorial bound. -/
theorem volterraIter_pointwise (L : ℝ → Mat4) (hL : Integrable L) (f : MatrixBCF) :
    ∀ n x, ‖volterraIter L hL n f x‖ ≤ volterraTail L x ^ n / (n.factorial : ℝ) * ‖f‖ := by
  intro n
  induction n with
  | zero => intro x; simpa only [volterraIter, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul] using f.norm_coe_le_norm x
  | succ n ih =>
    intro x
    have hgn : Integrable (fun u => ‖L u‖ * volterraTail L u ^ n / (n.factorial : ℝ) * ‖f‖) := by
      exact ((realTail_weight_integrable hL.norm (fun _ => norm_nonneg _) n).div_const _).mul_const _
    change ‖-(∫ u in Ioi x, L u * volterraIter L hL n f u)‖ ≤ _
    rw [norm_neg]
    calc
      _ ≤ ∫ u in Ioi x, ‖L u * volterraIter L hL n f u‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ u in Ioi x, (‖L u‖ * volterraTail L u ^ n / (n.factorial : ℝ) * ‖f‖) := by
        apply integral_mono (volterra_product_integrable hL (volterraIter L hL n f)).norm.integrableOn hgn.integrableOn
        intro u
        calc
          _ ≤ ‖L u‖ * ‖volterraIter L hL n f u‖ := norm_mul_le _ _
          _ ≤ ‖L u‖ * (volterraTail L u ^ n / (n.factorial : ℝ) * ‖f‖) :=
            mul_le_mul_of_nonneg_left (ih u) (norm_nonneg _)
          _ = _ := by ring
      _ = volterraTail L x ^ (n+1) / ((n+1).factorial : ℝ) * ‖f‖ := by
        rw [integral_mul_const, integral_div]
        change ((∫ u in Ioi x, ‖L u‖ * realTail (fun u => ‖L u‖) u ^ n) / (n.factorial : ℝ)) * ‖f‖ = _
        rw [realTail_power_integral hL.norm (fun _ => norm_nonneg _) n x]
        simp only [Nat.factorial_succ, Nat.cast_mul]
        dsimp [volterraTail, realTail]
        ring

theorem volterraIter_norm (L : ℝ → Mat4) (hL : Integrable L) (f : MatrixBCF) (n : ℕ) :
    ‖volterraIter L hL n f‖ ≤ volterraMass L ^ n / (n.factorial : ℝ) * ‖f‖ := by
  have hM := volterraMass_nonneg L
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro x
  apply (volterraIter_pointwise L hL f n x).trans
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (volterraTail_nonneg L x) (volterraTail_le_mass hL x) n)
      (by positivity)) (norm_nonneg f)

theorem volterraIter_summable (L : ℝ → Mat4) (hL : Integrable L) (f : MatrixBCF) :
    Summable (fun n => volterraIter L hL n f) := by
  apply Summable.of_norm_bounded ((Real.summable_pow_div_factorial (volterraMass L)).mul_right ‖f‖)
  exact volterraIter_norm L hL f

/-- An actual convergent series solution, with no small-total-mass restriction. -/
noncomputable def volterraSeries (L : ℝ → Mat4) (hL : Integrable L) : MatrixBCF :=
  ∑' n, volterraIter L hL n (BoundedContinuousFunction.const ℝ (1 : Mat4))

theorem volterraSeries_fixed (L : ℝ → Mat4) (hL : Integrable L) :
    volterraSeries L hL = BoundedContinuousFunction.const ℝ (1 : Mat4) -
      volterraCLM L hL (volterraSeries L hL) := by
  have hs := volterraIter_summable L hL (BoundedContinuousFunction.const ℝ (1 : Mat4))
  unfold volterraSeries
  rw [volterraCLM L hL |>.map_tsum hs]
  rw [hs.tsum_eq_zero_add]
  simp only [volterraIter]
  rw [tsum_neg]
  rfl

theorem volterraSeries_equation (L : ℝ → Mat4) (hL : Integrable L) :
    ∀ x, volterraSeries L hL x = 1 - ∫ u in Ioi x, L u * volterraSeries L hL u := by
  intro x
  exact congrArg (fun f : MatrixBCF => f x) (volterraSeries_fixed L hL)

lemma matrixBCF_const_one_norm : ‖BoundedContinuousFunction.const ℝ (1 : Mat4)‖ = 1 := by
  apply le_antisymm
  · simpa only [norm_one] using BoundedContinuousFunction.norm_const_le (α := ℝ) (1 : Mat4)
  · simpa only [BoundedContinuousFunction.const_apply, norm_one] using
      (BoundedContinuousFunction.const ℝ (1 : Mat4)).norm_coe_le_norm (0 : ℝ)

/-- Sharp variable-coefficient exponential estimate, derived from the
factorial series and its pointwise tail, not from a constant-coefficient bound. -/
theorem volterraSeries_sharp_tail (L : ℝ → Mat4) (hL : Integrable L) (x : ℝ) :
    ‖volterraSeries L hL x - 1‖ ≤ Real.exp (volterraTail L x) - 1 := by
  let e := BoundedContinuousFunction.const ℝ (1 : Mat4)
  have hs := volterraIter_summable L hL e
  have he : volterraSeries L hL - e = ∑' n, volterraIter L hL (n+1) e := by
    unfold volterraSeries
    rw [hs.tsum_eq_zero_add]
    simp only [volterraIter]
    abel
  have heval := congrArg (fun f : MatrixBCF => f x) he
  have hsum := (BoundedContinuousFunction.evalCLM ℝ x).map_tsum (hs.comp_injective (i := fun n : ℕ => n + 1) (fun m n h => Nat.add_right_cancel h))
  change (∑' n, volterraIter L hL (n+1) e) x = ∑' n, volterraIter L hL (n+1) e x at hsum
  change volterraSeries L hL x - 1 = (∑' n, volterraIter L hL (n+1) e) x at heval
  rw [hsum] at heval
  rw [heval]
  have hreal : HasSum (fun n => volterraTail L x ^ n / (n.factorial : ℝ)) (Real.exp (volterraTail L x)) := by
    have hh := (Real.summable_pow_div_factorial (volterraTail L x)).hasSum
    simpa only [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div] using hh
  have ht : HasSum (fun n => volterraTail L x ^ (n+1) / ((n+1).factorial : ℝ))
      (Real.exp (volterraTail L x) - 1) := by
    have hh := (hasSum_nat_add_iff' 1).mpr hreal
    simpa using hh
  apply tsum_of_norm_bounded ht
  intro n
  simpa only [e, matrixBCF_const_one_norm, mul_one] using volterraIter_pointwise L hL e (n+1) x

end Inflation

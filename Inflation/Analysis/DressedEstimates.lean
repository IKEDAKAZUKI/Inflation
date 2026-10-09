import Inflation.Analysis.DressedFundamental

namespace Inflation
open MeasureTheory Set
open scoped Matrix.Norms.L2Operator

/-- Error of the ordered product used to construct the fundamental matrix. -/
theorem nearIdentity_product_error (P Z : Mat4) :
    ‖(1 - P) * Z - 1‖ ≤ ‖P‖ + (1 + ‖P‖) * ‖Z - 1‖ := by
  have he : (1 - P) * Z - 1 = -P + (1 - P) * (Z - 1) := by noncomm_ring
  rw [he]
  calc
    _ ≤ ‖-P‖ + ‖(1 - P) * (Z - 1)‖ := norm_add_le _ _
    _ ≤ ‖P‖ + ‖1 - P‖ * ‖Z - 1‖ := by
      rw [norm_neg]
      exact add_le_add le_rfl (norm_mul_le (1 - P) (Z - 1))
    _ ≤ ‖P‖ + (1 + ‖P‖) * ‖Z - 1‖ := by
      apply add_le_add le_rfl
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      simpa only [norm_one] using norm_sub_le (1 : Mat4) P

/-- Quantitative normalization is derived for the explicitly constructed F. -/
theorem dressedFundamental_tail_bound (a : ℝ) (P Ko Kr : ℝ → Mat4)
    (hL : IntegrableOn (fun u => nearIdentityGenerator (P u) (Ko u) (Kr u)) (Ioi a))
    {x : ℝ} (hx : a ≤ x) :
    ‖dressedFundamental a P Ko Kr hL x - 1‖ ≤
      ‖P x‖ + (1 + ‖P x‖) *
        (Real.exp (∫ u in Ioi x, ‖nearIdentityGenerator (P u) (Ko u) (Kr u)‖) - 1) := by
  apply (nearIdentity_product_error (P x) _).trans
  exact add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (normalizedHalfLine_sharp_tail hL hx)
      (by positivity : 0 ≤ 1 + ‖P x‖))

/-- Substituting explicit envelope bounds preserves the variable exponent. -/
theorem dressedFundamental_envelope_bound (a : ℝ) (P Ko Kr : ℝ → Mat4)
    (hL : IntegrableOn (fun u => nearIdentityGenerator (P u) (Ko u) (Kr u)) (Ioi a))
    {x p t : ℝ} (hx : a ≤ x) (hp : ‖P x‖ ≤ p)
    (ht : (∫ u in Ioi x, ‖nearIdentityGenerator (P u) (Ko u) (Kr u)‖) ≤ t) :
    ‖dressedFundamental a P Ko Kr hL x - 1‖ ≤ p + (1 + p) * (Real.exp t - 1) := by
  have hn : 0 ≤ ∫ u in Ioi x, ‖nearIdentityGenerator (P u) (Ko u) (Kr u)‖ :=
    integral_nonneg (fun _ => norm_nonneg _)
  have he : 0 ≤ Real.exp (∫ u in Ioi x, ‖nearIdentityGenerator (P u) (Ko u) (Kr u)‖) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp_iff.mpr hn)
  apply (dressedFundamental_tail_bound a P Ko Kr hL hx).trans
  apply add_le_add hp
  exact mul_le_mul (add_le_add le_rfl hp)
    (sub_le_sub_right (Real.exp_le_exp.mpr ht) 1) he
    (by linarith [norm_nonneg (P x)])

end Inflation

import Inflation.Symplectic.InverseBounds
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

namespace Inflation
open MeasureTheory Set
open scoped Matrix.Norms.L2Operator

/-- The actual noncommutative transformed generator. Factor order is fixed. -/
noncomputable def nearIdentityGenerator (P Ko Kr : Mat4) : Mat4 :=
  (1 - P)⁻¹ * (-Ko * P + Kr * (1 - P))

theorem nearIdentity_isUnit {P : Mat4} (hP : ‖P‖ ≤ (1 / 2 : ℝ)) :
    IsUnit (1 - P) := isUnit_one_sub_of_norm_lt_one (by linarith)

theorem nearIdentity_inverse_norm {P : Mat4} (hP : ‖P‖ ≤ (1 / 2 : ℝ)) :
    ‖(1 - P)⁻¹‖ ≤ 2 := by
  have hlt : ‖P‖ < 1 := by linarith
  rw [Matrix.nonsing_inv_eq_ringInverse, ← geom_series_eq_inverse P hlt]
  have h := tsum_geometric_le_of_norm_lt_one P hlt
  simp only [norm_one, sub_self, zero_add] at h
  apply h.trans
  have hi := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 2)
    (show (1 / 2 : ℝ) ≤ 1 - ‖P‖ by linarith)
  norm_num [one_div] at hi
  exact hi

/-- Cancellation identity used after differentiating F=(I-P)Z. -/
theorem nearIdentity_generator_factorization {P Ko Kr : Mat4}
    (hP : ‖P‖ ≤ (1 / 2 : ℝ)) :
    (1 - P) * nearIdentityGenerator P Ko Kr = -Ko * P + Kr * (1 - P) := by
  unfold nearIdentityGenerator
  rw [← mul_assoc, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (nearIdentity_isUnit hP)), one_mul]

/-- The domination estimate is in the Euclidean operator norm. The stronger
2g+2||Kr|| estimate implies the manuscript's 2g+3||Kr|| estimate. -/
theorem nearIdentity_generator_norm_strong {P Ko Kr : Mat4} {g : ℝ}
    (hP : ‖P‖ ≤ (1 / 2 : ℝ))
    (hg : ‖P‖ * (‖Ko‖ + ‖Kr‖) ≤ g) :
    ‖nearIdentityGenerator P Ko Kr‖ ≤ 2 * g + 2 * ‖Kr‖ := by
  have alg : -Ko * P + Kr * (1 - P) = Kr - (Ko + Kr) * P := by noncomm_ring
  have hnum : ‖Kr - (Ko + Kr) * P‖ ≤ ‖Kr‖ + g := by
    calc
      _ ≤ ‖Kr‖ + ‖(Ko + Kr) * P‖ := norm_sub_le _ _
      _ ≤ ‖Kr‖ + ‖Ko + Kr‖ * ‖P‖ := add_le_add (le_refl _) (norm_mul_le _ _)
      _ ≤ ‖Kr‖ + (‖Ko‖ + ‖Kr‖) * ‖P‖ :=
        add_le_add (le_refl _) (mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _))
      _ ≤ ‖Kr‖ + g := by rw [mul_comm (‖Ko‖ + ‖Kr‖)]; exact add_le_add (le_refl _) hg
  unfold nearIdentityGenerator
  rw [alg]
  calc
    _ ≤ ‖(1 - P)⁻¹‖ * ‖Kr - (Ko + Kr) * P‖ := norm_mul_le _ _
    _ ≤ 2 * (‖Kr‖ + g) := mul_le_mul (nearIdentity_inverse_norm hP) hnum (norm_nonneg _) (by norm_num)
    _ = 2 * g + 2 * ‖Kr‖ := by ring

theorem nearIdentity_generator_norm {P Ko Kr : Mat4} {g : ℝ}
    (hP : ‖P‖ ≤ (1 / 2 : ℝ))
    (hg : ‖P‖ * (‖Ko‖ + ‖Kr‖) ≤ g) :
    ‖nearIdentityGenerator P Ko Kr‖ ≤ 2 * g + 3 * ‖Kr‖ := by
  have h := nearIdentity_generator_norm_strong hP hg
  linarith [norm_nonneg Kr]

/-- General measurable-kernel version: integrability is derived by domination,
not encoded as a field of the desired transformed generator. -/
theorem nearIdentity_generator_integrableOn
    {P Ko Kr : ℝ → Mat4} {g : ℝ → ℝ} {a : ℝ}
    (hP : ∀ x ∈ Ici a, ‖P x‖ ≤ (1 / 2 : ℝ))
    (hg : ∀ x ∈ Ici a, ‖P x‖ * (‖Ko x‖ + ‖Kr x‖) ≤ g x)
    (hgi : IntegrableOn g (Ici a)) (hri : IntegrableOn Kr (Ici a))
    (hm : AEStronglyMeasurable (fun x => nearIdentityGenerator (P x) (Ko x) (Kr x))
      (volume.restrict (Ici a))) :
    IntegrableOn (fun x => nearIdentityGenerator (P x) (Ko x) (Kr x)) (Ici a) := by
  apply ((hgi.const_mul 2).add (hri.norm.const_mul 3)).mono' hm
  filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
  exact nearIdentity_generator_norm (hP x hx) (hg x hx)

/-- Integrated manuscript bound for the actual transformed generator. This
requires genuine integrability and never uses the default value of a divergent integral. -/
theorem nearIdentity_generator_tail_bound
    {P Ko Kr : ℝ → Mat4} {g : ℝ → ℝ} {a cK epsO epsR : ℝ}
    (hP : ∀ x ∈ Ici a, ‖P x‖ ≤ (1 / 2 : ℝ))
    (hg : ∀ x ∈ Ici a, ‖P x‖ * (‖Ko x‖ + ‖Kr x‖) ≤ g x)
    (hgi : IntegrableOn g (Ici a)) (hri : IntegrableOn Kr (Ici a))
    (hm : AEStronglyMeasurable (fun x => nearIdentityGenerator (P x) (Ko x) (Kr x))
      (volume.restrict (Ici a)))
    (hgt : (∫ x in Ici a, g x) ≤ cK * (epsO + epsR))
    (hrt : (∫ x in Ici a, ‖Kr x‖) ≤ epsR) :
    (∫ x in Ici a, ‖nearIdentityGenerator (P x) (Ko x) (Kr x)‖) ≤
      2 * cK * epsO + (2 * cK + 3) * epsR := by
  have hLi := nearIdentity_generator_integrableOn hP hg hgi hri hm
  have hb : (∫ x in Ici a, ‖nearIdentityGenerator (P x) (Ko x) (Kr x)‖) ≤
      ∫ x in Ici a, (2 * g x + 3 * ‖Kr x‖) := by
    apply integral_mono_ae hLi.norm ((hgi.const_mul 2).add (hri.norm.const_mul 3))
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
    exact nearIdentity_generator_norm (hP x hx) (hg x hx)
  rw [integral_add (hgi.const_mul 2) (hri.norm.const_mul 3), integral_const_mul, integral_const_mul] at hb
  nlinarith

end Inflation

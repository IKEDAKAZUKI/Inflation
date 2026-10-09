import Inflation.Bosonic.ExponentialVectors
import Inflation.Bosonic.PureLossLocal
import Inflation.Bosonic.TraceMatrixUnits

section


/-! Factorial-normalized action of the ORIGINAL binomial loss weights.
Both endpoints are retained: no division by sqrt(eta) is used. -/
noncomputable section
namespace Inflation.Bosonic

lemma pure_loss_weight_factorials (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) (a l : ℕ) :
    pureLossWeight η (a+l) l * Real.sqrt (a.factorial : ℝ) * Real.sqrt (l.factorial : ℝ) =
      Real.sqrt ((a+l).factorial : ℝ) * (Real.sqrt η)^a * (Real.sqrt (1-η))^l := by
  have he : ((Real.sqrt η)^a)^2 = η^a := by
    rw [← pow_mul, Nat.mul_comm a 2, pow_mul, Real.sq_sqrt h0]
  have hr : ((Real.sqrt (1-η))^l)^2 = (1-η)^l := by
    rw [← pow_mul, Nat.mul_comm l 2, pow_mul, Real.sq_sqrt (sub_nonneg.mpr h1)]
  have hf : ((a+l).choose l : ℝ) * (a.factorial : ℝ) * (l.factorial : ℝ) =
      ((a+l).factorial : ℝ) := by
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial a l
  have hh :
      (pureLossWeight η (a+l) l * Real.sqrt (a.factorial : ℝ) * Real.sqrt (l.factorial : ℝ))^2 =
      (Real.sqrt ((a+l).factorial : ℝ) * (Real.sqrt η)^a * (Real.sqrt (1-η))^l)^2 := by
    simp only [mul_pow, pure_loss_weight_square h0 h1, Nat.add_sub_cancel,
      Real.sq_sqrt (Nat.cast_nonneg _), he, hr]
    rw [← hf]
    ring
  have hL : 0 ≤ pureLossWeight η (a+l) l * Real.sqrt (a.factorial : ℝ) *
      Real.sqrt (l.factorial : ℝ) :=
    mul_nonneg (mul_nonneg (pure_loss_weight_nonneg η (a+l) l)
      (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hR : 0 ≤ Real.sqrt ((a+l).factorial : ℝ) * (Real.sqrt η)^a *
      (Real.sqrt (1-η))^l := by positivity
  nlinarith

/-- The coefficient identity required by the same Kraus map, without changing
its weight convention or removing eta=0 or eta=1. -/
theorem pure_loss_exponential_coefficient (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1)
    (a l : ℕ) (z : ℂ) :
    (pureLossWeight η (a+l) l : ℂ) * exponentialCoefficient z (a+l) =
      exponentialCoefficient ((Real.sqrt (1-η) : ℂ) * z) l *
        exponentialCoefficient ((Real.sqrt η : ℂ) * z) a := by
  have hfac (m : ℕ) : (Real.sqrt (m.factorial : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by exact_mod_cast Nat.factorial_pos m)).ne'
  have hw : (pureLossWeight η (a+l) l : ℂ) * (Real.sqrt (a.factorial : ℝ) : ℂ) *
      (Real.sqrt (l.factorial : ℝ) : ℂ) =
      (Real.sqrt ((a+l).factorial : ℝ) : ℂ) * (Real.sqrt η : ℂ)^a *
        (Real.sqrt (1-η) : ℂ)^l := by
    exact_mod_cast pure_loss_weight_factorials η h0 h1 a l
  simp only [exponentialCoefficient, pow_add, mul_pow]
  field_simp [hfac]
  linear_combination z^a * z^l * hw

end Inflation.Bosonic

end

end

section


/-! Original Kraus action on off-diagonal exponential dyads, including all
reference vectors and both endpoint transmissivities. Absolute trace-norm
convergence is proved before summing the exponential series. -/
noncomputable section
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace

/-- Action of the Kraus operator on exponential vectors. -/
theorem pure_loss_kraus_exponential_product {κ : Type*}
    (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) (l : ℕ) (z : ℂ) (y : FockSpace κ) :
    pureLossKraus η h0 h1 l (fockProduct (exponentialVector z) y) =
      exponentialCoefficient ((Real.sqrt (1-η) : ℂ) * z) l •
        fockProduct (exponentialVector ((Real.sqrt η : ℂ) * z)) y := by
  apply lp.ext
  funext p
  rcases p with ⟨a,r⟩
  simp only [pure_loss_kraus_apply, fock_product_apply, exponential_vector_apply,
    lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  rw [← mul_assoc, pure_loss_exponential_coefficient η h0 h1]
  ring

namespace FockTraceClass

/-- The actual Kraus dyad series is absolutely summable in the ORIGINAL trace
norm, even for arbitrary infinite-support vectors. -/
theorem pure_loss_rankOne_absolute {κ : Type*} (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1)
    (u v : FockSpace (ℕ × κ)) :
    Summable (fun l : ℕ => ‖sandwich (pureLossKraus η h0 h1 l)
      (pureLossKraus η h0 h1 l).adjoint (rankOneOp u v)‖) := by
  have hs := (pure_loss_kraus_square_sum η h0 h1 u).summable.add
    (pure_loss_kraus_square_sum η h0 h1 v).summable
  apply hs.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro l
  simp only [sandwich_rankOne, ContinuousLinearMap.adjoint_adjoint, rankOneOp_norm]
  nlinarith [sq_nonneg (‖pureLossKraus η h0 h1 l u‖ - ‖pureLossKraus η h0 h1 l v‖),
    sq_nonneg ‖pureLossKraus η h0 h1 l u‖, sq_nonneg ‖pureLossKraus η h0 h1 l v‖]

lemma pure_loss_exponential_scalar_sum (η : ℝ) (h1 : η ≤ 1) (z w : ℂ) :
    HasSum (fun l : ℕ => exponentialCoefficient ((Real.sqrt (1-η) : ℂ)*z) l *
      star (exponentialCoefficient ((Real.sqrt (1-η) : ℂ)*w) l))
      (Complex.exp ((1-η : ℂ)*z*star w)) := by
  let s : ℂ := Real.sqrt (1-η)
  have he : star (s*w)*(s*z) = (1-η : ℂ)*z*star w := by
    have hs : s^2 = (1-η : ℂ) := by
      dsimp [s]
      exact_mod_cast Real.sq_sqrt (sub_nonneg.mpr h1)
    simp only [star_mul, s, Complex.star_def, Complex.conj_ofReal]
    dsimp [s] at hs
    linear_combination z * (starRingEnd ℂ w) * hs
  have ht : HasSum (fun l : ℕ => exponentialCoefficient (s*z) l *
      star (exponentialCoefficient (s*w) l)) (Complex.exp (star (s*w)*(s*z))) := by
    have h := NormedSpace.expSeries_div_hasSum_exp (star (s*w)*(s*z))
    rw [← Complex.exp_eq_exp_ℂ] at h
    apply h.congr_fun
    intro l
    exact (mul_comm _ _).trans (exponential_coefficient_product (s*w) (s*z) l)
  rw [he] at ht
  exact ht

/-- The SAME original pureLoss map on every off-diagonal exponential dyad,
with arbitrary reference factors. The channel is not redefined by this formula. -/
theorem pure_loss_exponential_dyad {κ : Type*} (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1)
    (z w : ℂ) (u v : FockSpace κ) :
    pureLoss η h0 h1 (rankOneOp (fockProduct (exponentialVector z) u)
      (fockProduct (exponentialVector w) v)) =
      Complex.exp ((1-η : ℂ)*z*star w) •
        rankOneOp (fockProduct (exponentialVector ((Real.sqrt η : ℂ)*z)) u)
          (fockProduct (exponentialVector ((Real.sqrt η : ℂ)*w)) v) := by
  have habs := pure_loss_rankOne_absolute η h0 h1
    (fockProduct (exponentialVector z) u) (fockProduct (exponentialVector w) v)
  have hactual := pure_loss_hasSum η h0 h1
    (rankOneOp (fockProduct (exponentialVector z) u) (fockProduct (exponentialVector w) v))
  have hexp := (pure_loss_exponential_scalar_sum η h1 z w).smul_const
    (rankOneOp (fockProduct (exponentialVector ((Real.sqrt η : ℂ)*z)) u)
      (fockProduct (exponentialVector ((Real.sqrt η : ℂ)*w)) v))
  have hs := habs.of_norm
  simp only [sandwich_rankOne, ContinuousLinearMap.adjoint_adjoint,
    pure_loss_kraus_exponential_product, rankOneOp_smul_left, rankOneOp_smul_right,
    smul_smul] at hactual
  exact hactual.unique (by simpa only [mul_comm] using hexp)

lemma unit_reference_drop_product (x : FockSpace ℕ) :
    unitReferenceDrop ℕ (fockProduct x (ket () : FockSpace Unit)) = x := by
  apply lp.ext
  funext a
  change x a * (ket () : FockSpace Unit) () = x a
  simp

/-- The original LOCAL channel inherits the derived formula. -/
theorem pure_loss_local_exponential_dyad (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) (z w : ℂ) :
    pureLossLocal η h0 h1 (rankOneOp (exponentialVector z) (exponentialVector w)) =
      Complex.exp ((1-η : ℂ)*z*star w) •
        rankOneOp (exponentialVector ((Real.sqrt η : ℂ)*z))
          (exponentialVector ((Real.sqrt η : ℂ)*w)) := by
  simp only [pureLossLocal, ContinuousLinearMap.comp_apply, right_product_rankOne,
    pure_loss_exponential_dyad, map_smul, isometryPush_rankOne, unit_reference_drop_product]

end FockTraceClass
end Inflation.Bosonic

end

end

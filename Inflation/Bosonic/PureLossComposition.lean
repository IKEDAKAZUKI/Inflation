import Inflation.Bosonic.ChannelCharacteristicUniqueness
import Inflation.Bosonic.PureLossWeyl

/-! Actual composition of the existing infinite-Kraus pure-loss channels.
The matrix/characteristic composition is returned to equality of the original
maps, including all reference extensions. This is a calibration example, not
an assertion that the general manuscript MS/QSI channel has been constructed.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open InnerProductSpace
namespace FockTraceClass

lemma loss_parameter_product_le_one {η θ : ℝ} (hη : η ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    η*θ ≤ 1 := by
  exact (mul_le_mul_of_nonneg_right hη hθ0).trans (by simpa using hθ1)

lemma loss_noise_exponent_composition (η θ : ℝ) (hη0 : 0 ≤ η) (α : ℂ) :
    -(1-η : ℂ)*star α*α/2 -
      (1-θ : ℂ)*star ((Real.sqrt η : ℂ)*α)*((Real.sqrt η : ℂ)*α)/2 =
      -(1-η*θ : ℂ)*star α*α/2 := by
  have hs : (Real.sqrt η : ℂ)^2 = (η : ℂ) := by exact_mod_cast Real.sq_sqrt hη0
  simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
  linear_combination -(1-θ : ℂ)*(starRingEnd ℂ α)*α/2 * hs

/-- Literal composition on every trace-class input; both loss endpoints included. -/
theorem pure_loss_local_composition (η θ : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (pureLossLocal η hη0 hη1).comp (pureLossLocal θ hθ0 hθ1) =
      pureLossLocal (η*θ) (mul_nonneg hη0 hθ0) (loss_parameter_product_le_one hη1 hθ0 hθ1) := by
  apply ContinuousLinearMap.ext
  intro T
  apply displacement_characteristic_injective
  funext α
  change boundedPairing (displacement α) (pureLossLocal η hη0 hη1 (pureLossLocal θ hθ0 hθ1 T)) =
    boundedPairing (displacement α)
      (pureLossLocal (η*θ) (mul_nonneg hη0 hθ0) (loss_parameter_product_le_one hη1 hθ0 hθ1) T)
  rw [pure_loss_displacement_characteristic η hη0 hη1,
    pure_loss_displacement_characteristic θ hθ0 hθ1,
    pure_loss_displacement_characteristic (η*θ) (mul_nonneg hη0 hθ0)
      (loss_parameter_product_le_one hη1 hθ0 hθ1)]
  have ha : (Real.sqrt θ : ℂ)*((Real.sqrt η : ℂ)*α) = (Real.sqrt (η*θ) : ℂ)*α := by
    rw [Real.sqrt_mul hη0, Complex.ofReal_mul]
    ring
  rw [ha, ← mul_assoc, ← Complex.exp_add]
  congr 2
  simpa only [sub_eq_add_neg, neg_div, neg_mul, Complex.ofReal_mul] using loss_noise_exponent_composition η θ hη0 α

/-- The pure-loss channel at full transmission is the identity map on trace-class inputs. -/
theorem pure_loss_local_one : pureLossLocal 1 (by norm_num) (by norm_num) = ContinuousLinearMap.id ℂ _ := by
  apply ContinuousLinearMap.ext
  intro T
  apply displacement_characteristic_injective
  funext α
  change boundedPairing (displacement α) (pureLossLocal 1 (by norm_num) (by norm_num) T) =
    boundedPairing (displacement α) T
  rw [pure_loss_displacement_characteristic]
  simp

end FockTraceClass
open FockTraceClass

/-- Full channel equality, not just equality of one-time covariance matrices. -/
theorem pure_loss_channel_composition (η θ : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (pureLossFockChannel η hη0 hη1).comp (pureLossFockChannel θ hθ0 hθ1) =
      pureLossFockChannel (η*θ) (mul_nonneg hη0 hθ0) (loss_parameter_product_le_one hη1 hθ0 hθ1) := by
  apply FockChannel.eq_of_map_eq
  exact pure_loss_local_composition η θ hη0 hη1 hθ0 hθ1

/-- The same composition law holds for every reference type and every joint S1 input. -/
theorem pure_loss_tensor_composition (η θ : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (κ : Type) (T : FockTraceClass (ℕ × κ)) :
    pureLoss η hη0 hη1 (pureLoss θ hθ0 hθ1 T) =
      pureLoss (η*θ) (mul_nonneg hη0 hθ0) (loss_parameter_product_le_one hη1 hθ0 hθ1) T :=
  congrArg (fun C : FockChannel ℕ ℕ => C.tensor κ T)
    (pure_loss_channel_composition η θ hη0 hη1 hθ0 hθ1)

/-- At the transparent endpoint the whole actual channel is the identity. -/
theorem pure_loss_channel_one :
    pureLossFockChannel 1 (by norm_num) (by norm_num) = FockChannel.identity ℕ := by
  apply FockChannel.eq_of_map_eq
  exact pure_loss_local_one

end Inflation.Bosonic

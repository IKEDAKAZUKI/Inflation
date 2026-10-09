import Inflation.Bosonic.LossAmplifierParameters
import Inflation.Bosonic.SqueezingChannel
import Inflation.Bosonic.PureLossComposition

/-! An actual phase-insensitive Gaussian channel constructed from the original
loss Kraus map and the original squeezing dilation. Its Weyl action is proved
on every complex trace-class input. Equality below includes every reference
extension; it is not covariance-level equality. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open FockTraceClass

/-- Apply loss first, then the vacuum amplifier. All reference maps are inherited
from literal channel composition, not specified by a characteristic formula. -/
def canonicalLossAmplifier (tau y : ℝ) (ht : 0 ≤ tau) (hcp : |1-tau| / 2 ≤ y) :
    FockChannel ℕ ℕ :=
  (vacuumAmplifier (gainSqueezingParameter (canonicalAmplifierGain tau y))
    (gain_squeezing_parameter_range _ (canonical_gain_bounds tau y hcp).1).1
    (gain_squeezing_parameter_range _ (canonical_gain_bounds tau y hcp).1).2).comp
      (pureLossFockChannel (canonicalLossTransmission tau y)
        (canonical_loss_range tau y ht hcp).1 (canonical_loss_range tau y ht hcp).2)

/-- The exact all-input law, including the noiseless identity and zero response. -/
theorem canonical_loss_amplifier_weyl (tau y : ℝ) (ht : 0 ≤ tau)
    (hcp : |1-tau| / 2 ≤ y) (T : FockTraceClass ℕ) (xi : WeylSpace) :
    fockTrace (((canonicalLossAmplifier tau y ht hcp).map T).val * weyl xi) =
      Complex.exp ((-y * ‖xi‖^2 / 2 : ℝ) : ℂ) *
        fockTrace (T.val * weyl (Real.sqrt tau • xi)) := by
  let G := canonicalAmplifierGain tau y
  let eta := canonicalLossTransmission tau y
  let lam := gainSqueezingParameter G
  have hG : 1 ≤ G := (canonical_gain_bounds tau y hcp).1
  have he := canonical_loss_range tau y ht hcp
  have hl := gain_squeezing_parameter_range G hG
  change fockTrace (((vacuumAmplifier lam hl.1 hl.2).map
    (pureLossLocal eta he.1 he.2 T)).val * weyl xi) = _
  rw [vacuum_amplifier_weyl_law, pure_loss_weyl_trace_formula]
  have hc : 0 ≤ squeezingScale lam := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hn : -(squeezingScale lam * lam)^2 * ‖xi‖^2 / 4 +
      -(1-eta) * ‖squeezingScale lam • xi‖^2 / 4 = -y * ‖xi‖^2 / 2 := by
    rw [gain_squeezing_noise G hG, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc,
      mul_pow, gain_squeezing_scale_square G hG]
    have hnoise : (1-eta)*G+(G-1)=2*y := canonical_loss_amplifier_noise tau y hcp
    linear_combination -(‖xi‖^2)/4 * hnoise
  rw [← mul_assoc, ← Complex.exp_add, ← Complex.ofReal_add, hn, smul_smul,
    canonical_loss_amplifier_response tau y ht hcp]

/-- No alternative actual map can have this all-input Weyl law. -/
theorem canonical_loss_amplifier_unique (tau y : ℝ) (ht : 0 ≤ tau)
    (hcp : |1-tau| / 2 ≤ y) (C : FockChannel ℕ ℕ)
    (hC : ∀ (T : FockTraceClass ℕ) (xi : WeylSpace),
      fockTrace ((C.map T).val * weyl xi) =
        Complex.exp ((-y * ‖xi‖^2 / 2 : ℝ) : ℂ) *
          fockTrace (T.val * weyl (Real.sqrt tau • xi))) :
    C = canonicalLossAmplifier tau y ht hcp := by
  apply FockChannel.eq_of_actual_weyl_action
  intro T xi
  rw [hC, canonical_loss_amplifier_weyl]

/-- CP of the composed scalar parameters is derived from the original bounds. -/
theorem canonical_cp_composition (t1 y1 t2 y2 : ℝ)
    (h2 : 0 ≤ t2) (hc1 : |1-t1| / 2 ≤ y1) (hc2 : |1-t2| / 2 ≤ y2) :
    |1-t2*t1| / 2 ≤ y2+t2*y1 := by
  have ha : |1-t2*t1| ≤ |1-t2| + t2*|1-t1| := by
    rw [show 1-t2*t1 = (1-t2)+t2*(1-t1) by ring]
    calc
      _ ≤ |1-t2| + |t2*(1-t1)| := abs_add_le _ _
      _ = _ := by rw [abs_mul, abs_of_nonneg h2]
  have hm := mul_le_mul_of_nonneg_left hc1 h2
  linarith

/-- Equality of the original operators and every original reference extension. -/
theorem canonical_loss_amplifier_composition (t1 y1 t2 y2 : ℝ)
    (h1 : 0 ≤ t1) (h2 : 0 ≤ t2)
    (hc1 : |1-t1| / 2 ≤ y1) (hc2 : |1-t2| / 2 ≤ y2) :
    (canonicalLossAmplifier t2 y2 h2 hc2).comp (canonicalLossAmplifier t1 y1 h1 hc1) =
      canonicalLossAmplifier (t2*t1) (y2+t2*y1) (mul_nonneg h2 h1)
        (canonical_cp_composition t1 y1 t2 y2 h2 hc1 hc2) := by
  apply FockChannel.eq_of_actual_weyl_action
  intro T xi
  change fockTrace (((canonicalLossAmplifier t2 y2 h2 hc2).map
    ((canonicalLossAmplifier t1 y1 h1 hc1).map T)).val * weyl xi) = _
  rw [canonical_loss_amplifier_weyl, canonical_loss_amplifier_weyl,
    canonical_loss_amplifier_weyl, smul_smul]
  have hs : Real.sqrt t1 * Real.sqrt t2 = Real.sqrt (t2*t1) := by
    rw [Real.sqrt_mul h2]
    ring
  rw [hs, ← mul_assoc, ← Complex.exp_add, ← Complex.ofReal_add]
  have hn : -y2 * ‖xi‖^2 / 2 + -y1 * ‖Real.sqrt t2 • xi‖^2 / 2 =
      -(y2+t2*y1) * ‖xi‖^2 / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, Real.sq_sqrt h2]
    ring
  rw [hn]

/-- Composition holds for arbitrary (including nonpositive) joint trace-class inputs. -/
theorem canonical_loss_amplifier_reference_composition (t1 y1 t2 y2 : ℝ)
    (h1 : 0 ≤ t1) (h2 : 0 ≤ t2)
    (hc1 : |1-t1| / 2 ≤ y1) (hc2 : |1-t2| / 2 ≤ y2)
    (kappa : Type) (T : FockTraceClass (ℕ × kappa)) :
    (canonicalLossAmplifier t2 y2 h2 hc2).tensor kappa
      ((canonicalLossAmplifier t1 y1 h1 hc1).tensor kappa T) =
      (canonicalLossAmplifier (t2*t1) (y2+t2*y1) (mul_nonneg h2 h1)
        (canonical_cp_composition t1 y1 t2 y2 h2 hc1 hc2)).tensor kappa T :=
  congrArg (fun C : FockChannel ℕ ℕ => C.tensor kappa T)
    (canonical_loss_amplifier_composition t1 y1 t2 y2 h1 h2 hc1 hc2)

/-- The transparent zero-noise endpoint is the actual identity channel. -/
theorem canonical_loss_amplifier_identity :
    canonicalLossAmplifier 1 0 (by norm_num) (by norm_num) = FockChannel.identity ℕ := by
  apply FockChannel.eq_of_actual_weyl_action
  intro T xi
  rw [canonical_loss_amplifier_weyl]
  simp [FockChannel.identity]

end Inflation.Bosonic

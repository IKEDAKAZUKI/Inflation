import Inflation.Bosonic.SqueezingUnitary

/-! Exact physical parameter conversion for a quantum-limited loss followed
by the already constructed quantum-limited amplifier. The CP bound is the
one-mode scalar bound; no channel existence is assumed by these identities. -/
noncomputable section
set_option autoImplicit false
namespace Inflation.Bosonic

/-- Gain of the amplifier in the canonical loss-amplifier decomposition. -/
def canonicalAmplifierGain (tau y : ℝ) : ℝ := y + (1 + tau) / 2

/-- Transmission of the loss stage. -/
def canonicalLossTransmission (tau y : ℝ) : ℝ := tau / canonicalAmplifierGain tau y

/-- Parameter of the existing two-mode-squeezing implementation. -/
def gainSqueezingParameter (G : ℝ) : ℝ := Real.sqrt (1 - 1 / G)

theorem canonical_gain_bounds (tau y : ℝ) (hcp : |1-tau| / 2 ≤ y) :
    1 ≤ canonicalAmplifierGain tau y ∧ tau ≤ canonicalAmplifierGain tau y := by
  have hleft := le_abs_self (1-tau)
  have hright := neg_le_abs (1-tau)
  unfold canonicalAmplifierGain
  constructor <;> linarith

theorem canonical_gain_pos (tau y : ℝ) (hcp : |1-tau| / 2 ≤ y) :
    0 < canonicalAmplifierGain tau y := by
  have h := (canonical_gain_bounds tau y hcp).1
  linarith

theorem canonical_loss_range (tau y : ℝ) (ht : 0 ≤ tau) (hcp : |1-tau| / 2 ≤ y) :
    0 ≤ canonicalLossTransmission tau y ∧ canonicalLossTransmission tau y ≤ 1 := by
  have hp := canonical_gain_pos tau y hcp
  exact ⟨div_nonneg ht hp.le, (div_le_one hp).mpr (canonical_gain_bounds tau y hcp).2⟩

theorem canonical_loss_pos (tau y : ℝ) (ht : 0 < tau) (hcp : |1-tau| / 2 ≤ y) :
    0 < canonicalLossTransmission tau y :=
  div_pos ht (canonical_gain_pos tau y hcp)

theorem gain_squeezing_parameter_square (G : ℝ) (hG : 1 ≤ G) :
    gainSqueezingParameter G ^ 2 = 1 - 1 / G := by
  have hp : 0 < G := lt_of_lt_of_le (by norm_num) hG
  exact Real.sq_sqrt (sub_nonneg.mpr ((div_le_one hp).mpr hG))

theorem gain_squeezing_parameter_range (G : ℝ) (hG : 1 ≤ G) :
    0 ≤ gainSqueezingParameter G ∧ gainSqueezingParameter G < 1 := by
  have hp : 0 < G := lt_of_lt_of_le (by norm_num) hG
  have hi := one_div_pos.mpr hp
  have hs := gain_squeezing_parameter_square G hG
  have hn : 0 ≤ gainSqueezingParameter G := Real.sqrt_nonneg _
  exact ⟨hn, by nlinarith⟩

theorem gain_squeezing_scale_square (G : ℝ) (hG : 1 ≤ G) :
    squeezingScale (gainSqueezingParameter G) ^ 2 = G := by
  have hp : 0 < G := lt_of_lt_of_le (by norm_num) hG
  have hs := gain_squeezing_parameter_square G hG
  have hw : 0 < 1 - gainSqueezingParameter G ^ 2 := by rw [hs]; linarith [one_div_pos.mpr hp]
  rw [squeezingScale, inv_pow, Real.sq_sqrt hw.le, hs]
  rw [show 1 - (1 - 1/G) = 1/G by ring]
  simp only [one_div, inv_inv]

theorem gain_squeezing_scale (G : ℝ) (hG : 1 ≤ G) :
    squeezingScale (gainSqueezingParameter G) = Real.sqrt G := by
  have hs := gain_squeezing_scale_square G hG
  have hp : 0 ≤ G := le_trans (by norm_num) hG
  have hc : 0 ≤ squeezingScale (gainSqueezingParameter G) := inv_nonneg.mpr (Real.sqrt_nonneg _)
  calc
    _ = Real.sqrt (squeezingScale (gainSqueezingParameter G)^2) := (Real.sqrt_sq hc).symm
    _ = Real.sqrt G := by rw [hs]

theorem gain_squeezing_noise (G : ℝ) (hG : 1 ≤ G) :
    (squeezingScale (gainSqueezingParameter G) * gainSqueezingParameter G)^2 = G-1 := by
  have hp : 0 < G := lt_of_lt_of_le (by norm_num) hG
  rw [mul_pow, gain_squeezing_scale_square G hG, gain_squeezing_parameter_square G hG]
  field_simp

theorem canonical_loss_amplifier_response (tau y : ℝ) (ht : 0 ≤ tau)
    (hcp : |1-tau| / 2 ≤ y) :
    Real.sqrt (canonicalLossTransmission tau y) *
      squeezingScale (gainSqueezingParameter (canonicalAmplifierGain tau y)) = Real.sqrt tau := by
  have hG := (canonical_gain_bounds tau y hcp).1
  have hp := canonical_gain_pos tau y hcp
  have he := (canonical_loss_range tau y ht hcp).1
  have hs : (Real.sqrt (canonicalLossTransmission tau y) *
      squeezingScale (gainSqueezingParameter (canonicalAmplifierGain tau y)))^2 = tau := by
    rw [mul_pow, Real.sq_sqrt he, gain_squeezing_scale_square _ hG]
    exact div_mul_cancel₀ tau hp.ne'
  have hn : 0 ≤ Real.sqrt (canonicalLossTransmission tau y) *
      squeezingScale (gainSqueezingParameter (canonicalAmplifierGain tau y)) :=
    mul_nonneg (Real.sqrt_nonneg _) (inv_nonneg.mpr (Real.sqrt_nonneg _))
  calc
    _ = Real.sqrt ((Real.sqrt (canonicalLossTransmission tau y) *
        squeezingScale (gainSqueezingParameter (canonicalAmplifierGain tau y)))^2) :=
      (Real.sqrt_sq hn).symm
    _ = Real.sqrt tau := by rw [hs]

theorem canonical_loss_amplifier_noise (tau y : ℝ) (hcp : |1-tau| / 2 ≤ y) :
    (1 - canonicalLossTransmission tau y) * canonicalAmplifierGain tau y +
      (canonicalAmplifierGain tau y - 1) = 2*y := by
  have hp := canonical_gain_pos tau y hcp
  unfold canonicalLossTransmission
  rw [sub_mul, one_mul, div_mul_cancel₀ tau hp.ne']
  unfold canonicalAmplifierGain
  ring

@[simp] theorem gain_squeezing_parameter_one : gainSqueezingParameter 1 = 0 := by
  norm_num [gainSqueezingParameter]

@[simp] theorem canonical_identity_gain : canonicalAmplifierGain 1 0 = 1 := by
  norm_num [canonicalAmplifierGain]

@[simp] theorem canonical_identity_loss : canonicalLossTransmission 1 0 = 1 := by
  norm_num [canonicalLossTransmission]

end Inflation.Bosonic

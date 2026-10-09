import Inflation.Bosonic.NoisyChannelMoments
import Inflation.Bosonic.LossAmplifierChannel

/-! The actual canonical loss-amplifier on arbitrary mixed SR inputs.
The loss output is first proved finite-energy, then used in the general
mixed-input amplifier theorem. No pure-source substitution is used. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic

lemma canonical_moment_response (tau y : ℝ) (ht : 0 ≤ tau) (hcp : |1-tau|/2 ≤ y) :
    (squeezingScale (gainSqueezingParameter (canonicalAmplifierGain tau y)) • (1 : OnePhaseMatrix)) *
      (Real.sqrt (canonicalLossTransmission tau y) • (1 : OnePhaseMatrix)) =
      Real.sqrt tau • (1 : OnePhaseMatrix) := by
  simp only [Matrix.smul_mul,Matrix.mul_smul,one_mul,smul_smul]
  congr 1
  exact canonical_loss_amplifier_response tau y ht hcp

lemma canonical_moment_noise (tau y : ℝ) (hcp : |1-tau|/2 ≤ y) :
    let G := canonicalAmplifierGain tau y
    let eta := canonicalLossTransmission tau y
    let l := gainSqueezingParameter G
    (((squeezingScale l*l)^2/2) • (1 : OnePhaseMatrix)) +
      (squeezingScale l • (1 : OnePhaseMatrix))*(((1-eta)/2) • (1 : OnePhaseMatrix))*
        (squeezingScale l • (1 : OnePhaseMatrix)).transpose = y • (1 : OnePhaseMatrix) := by
  dsimp only
  have hG := (canonical_gain_bounds tau y hcp).1
  have hg := gain_squeezing_scale_square _ hG
  have hn := canonical_loss_amplifier_noise tau y hcp
  rw [gain_squeezing_noise _ hG]
  simp only [Matrix.transpose_smul,Matrix.transpose_one,Matrix.smul_mul,Matrix.mul_smul,
    one_mul,smul_smul,← add_smul]
  congr 1
  linear_combination hn/2 + ((1-canonicalLossTransmission tau y)/2)*hg

/-- Finite output energy and original full covariance for every finite-energy mixed input. -/
theorem canonical_loss_amplifier_moment_law (tau y : ℝ) (ht : 0 ≤ tau)
    (hcp : |1-tau|/2 ≤ y) :
    HasJointMomentLaw (canonicalLossAmplifier tau y ht hcp)
      (Real.sqrt tau • (1 : OnePhaseMatrix)) (y • (1 : OnePhaseMatrix)) := by
  let G := canonicalAmplifierGain tau y
  let eta := canonicalLossTransmission tau y
  let l := gainSqueezingParameter G
  have he := canonical_loss_range tau y ht hcp
  have hl := gain_squeezing_parameter_range G (canonical_gain_bounds tau y hcp).1
  have h := joint_moment_law_comp _ _ _ _ _ _
    (pure_loss_joint_moment_law eta he.1 he.2) (vacuum_amplifier_joint_moment_law l hl.1 hl.2)
  have hX := canonical_moment_response tau y ht hcp
  have hY := canonical_moment_noise tau y hcp
  dsimp only [G,eta,l] at h
  rw [hX,hY] at h
  exact h

end Inflation.Bosonic

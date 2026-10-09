import Mukanov.Bosonic.QSIImplementedChannel
import Mukanov.Bosonic.CanonicalChannelMoments
import Mukanov.Bosonic.UnitaryChannelMoments

/-! The original anisotropic QSI channel has a moment law on every finite-energy
mixed system-reference input. Each intermediate energy domain is derived before
applying the next actual channel. No source-only amplifier theorem is reused. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder
namespace Mukanov.Bosonic

/-- General mixed-input moments of the actual source-derived canonical core. -/
theorem qsi_canonical_core_moment_law (mu N : ℝ) (D : Mat2) (hD : D.IsSymm)
    (hN : 0 ≤ N) (hCP : (qsiInfinitesimalCP D).PosSemidef) :
    HasJointMomentLaw (qsiCanonicalCore mu N D hD hN hCP)
      (Real.sqrt (Real.exp (-3*N)) • (1 : OnePhaseMatrix))
      (Real.sqrt (Matrix.det (qsiNoise mu N D)) • (1 : OnePhaseMatrix)) :=
  canonical_loss_amplifier_moment_law _ _ _ _

/-- Actual Hilbert conjugations transport the full finite-energy mixed-input law. -/
theorem qsi_positive_implemented_moment_law (mu N : ℝ) (D : Mat2) (hD : D.IsSymm)
    (hN : 0 < N) (hCP : (qsiInfinitesimalCP D).PosSemidef) :
    HasJointMomentLaw (qsiPositiveImplementedChannel mu N D hD hN hCP)
      (qsiXMatrix mu N) (qsiNoise mu N D) := by
  let L := positiveNoiseLeft (qsiNoise mu N D)
  let R := positiveResponseRight (qsiXMatrix mu N) (qsiNoise mu N D)
  have hL := symplectic_one_moment_law L (qsi_canonical_left_det mu N D hD hN hCP)
  have hR := symplectic_one_moment_law R (qsi_canonical_right_det mu N D hD hN hCP)
  have hC := qsi_canonical_core_moment_law mu N D hD hN.le hCP
  have h := joint_moment_law_comp _ _ _ _ _ _
    (joint_moment_law_comp _ _ _ _ _ _ hR hC) hL
  obtain ⟨_,_,_,_,_,_,hX,hY⟩ := qsi_positive_canonicalization mu N D hD hN hCP
  simp only [Mat2.transpose] at hX hY
  simpa only [Mat2.transpose, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    ← mul_assoc, hX,hY,L,R,qsiPositiveImplementedChannel] using h

/-- Original QSI finite-energy preservation and the full original X,Y covariance.
The independent inputs are the microscopic model and the input energy domain. -/
theorem qsi_implemented_moment_law (mu N : ℝ) (D : Mat2) (hD : D.IsSymm)
    (hN : 0 ≤ N) (hCP : (qsiInfinitesimalCP D).PosSemidef) :
    HasJointMomentLaw (qsiImplementedChannel mu N D hD hN hCP)
      (qsiXMatrix mu N) (qsiNoise mu N D) := by
  unfold qsiImplementedChannel
  split_ifs with hz
  · subst N
    have hx : qsiXMatrix mu 0 = 1 := by simp [qsiXMatrix]
    rw [hx,qsiNoise_zero]
    exact channel_moment_identity
  · exact qsi_positive_implemented_moment_law mu N D hD (lt_of_le_of_ne hN (Ne.symm hz)) hCP

end Mukanov.Bosonic

import Mukanov.Bosonic.GaussianWeylAction
import Mukanov.Bosonic.SymplecticOneMode
import Mukanov.Bosonic.CanonicalChannelMoments
import Mukanov.Bosonic.UnitaryChannelMoments
import Mukanov.Gaussian.PositiveCanonicalization

/-! Constructive regular one-mode Gaussian channels with positive response.
The same actual map has derived mixed-input energy and covariance laws. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder
namespace Mukanov.Bosonic

def regularGaussianChannel (X Y : Mat2) (hY : Y.PosSemidef)
    (hd : 0 < Matrix.det Y) (ht : 0 < Matrix.det X)
    (hcp : |1-Matrix.det X|/2 ≤ Real.sqrt (Matrix.det Y)) : FockChannel ℕ ℕ :=
  (symplecticOneChannel (positiveNoiseLeft Y) (positive_noise_left_det Y hY hd)).comp
    ((canonicalLossAmplifier (Matrix.det X) (Real.sqrt (Matrix.det Y)) ht.le hcp).comp
      (symplecticOneChannel (positiveResponseRight X Y) (positive_response_right_det X Y hY hd ht)))

/-- Complete characteristic law of the constructed map, with the original X and Y. -/
theorem regular_gaussian_channel_weyl (X Y : Mat2) (hY : Y.PosSemidef)
    (hd : 0 < Matrix.det Y) (ht : 0 < Matrix.det X)
    (hcp : |1-Matrix.det X|/2 ≤ Real.sqrt (Matrix.det Y)) :
    ActualGaussianWeylLaw (regularGaussianChannel X Y hY hd ht hcp) X Y := by
  let L := positiveNoiseLeft Y
  let R := positiveResponseRight X Y
  have hL := implemented_unitary_gaussian_law
    (symplecticOneUnitary L (positive_noise_left_det Y hY hd)) L
    (symplectic_one_implements L (positive_noise_left_det Y hY hd))
  have hR := implemented_unitary_gaussian_law
    (symplecticOneUnitary R (positive_response_right_det X Y hY hd ht)) R
    (symplectic_one_implements R (positive_response_right_det X Y hY hd ht))
  have hC := canonical_loss_amplifier_gaussian_law (Matrix.det X) (Real.sqrt (Matrix.det Y)) ht.le hcp
  have h := actual_gaussian_weyl_comp _ _ _ _ _ _
    (actual_gaussian_weyl_comp _ _ _ _ _ _ hR hC) hL
  have hx := positive_response_reconstruction X Y hY hd ht
  have hy := positive_noise_reconstruction Y hY hd
  simp only [Mat2.transpose] at hx hy
  simpa only [Mat2.transpose,Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add,← mul_assoc,
    hx,hy,L,R,regularGaussianChannel,symplecticOneChannel] using h

/-- Finite output energy is established at each actual intermediate channel.
The resulting full mixed-input moment law uses the original matrices. -/
theorem regular_gaussian_channel_moment_law (X Y : Mat2) (hY : Y.PosSemidef)
    (hd : 0 < Matrix.det Y) (ht : 0 < Matrix.det X)
    (hcp : |1-Matrix.det X|/2 ≤ Real.sqrt (Matrix.det Y)) :
    HasJointMomentLaw (regularGaussianChannel X Y hY hd ht hcp) X Y := by
  let L := positiveNoiseLeft Y
  let R := positiveResponseRight X Y
  have hL := symplectic_one_moment_law L (positive_noise_left_det Y hY hd)
  have hR := symplectic_one_moment_law R (positive_response_right_det X Y hY hd ht)
  have hC := canonical_loss_amplifier_moment_law (Matrix.det X) (Real.sqrt (Matrix.det Y)) ht.le hcp
  have h := joint_moment_law_comp _ _ _ _ _ _
    (joint_moment_law_comp _ _ _ _ _ _ hR hC) hL
  have hx := positive_response_reconstruction X Y hY hd ht
  have hy := positive_noise_reconstruction Y hY hd
  simp only [Mat2.transpose] at hx hy
  simpa only [Mat2.transpose,Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add,← mul_assoc,
    hx,hy,L,R,regularGaussianChannel] using h

lemma original_matrix_cp_bound (Phi : GaussianChannel1) (hCP : Phi.Physical) :
    |1-Matrix.det Phi.X|/2 ≤ Real.sqrt (Matrix.det Phi.Y) := by
  exact GaussianChannel1.physical_implies_CPScalar Phi hCP

/-- Characteristic uniqueness identifies the same arbitrary actual channel,
including all of its reference extensions, with the constructed realization. -/
theorem actual_regular_gaussian_eq_constructed (C : FockChannel ℕ ℕ) (Phi : GaussianChannel1)
    (hC : ActualGaussianWeylLaw C Phi.X Phi.Y) (hCP : Phi.Physical)
    (ht : 0 < Matrix.det Phi.X) (hd : 0 < Matrix.det Phi.Y) :
    C=regularGaussianChannel Phi.X Phi.Y (GaussianChannel1.physical_implies_noisePSD Phi hCP)
      hd ht (original_matrix_cp_bound Phi hCP) :=
  actual_gaussian_weyl_unique _ _ _ _ hC (regular_gaussian_channel_weyl _ _ _ _ _ _)

/-- No output energy, covariance, factorization or moment-law premise is supplied. -/
theorem actual_regular_gaussian_moment_law (C : FockChannel ℕ ℕ) (Phi : GaussianChannel1)
    (hC : ActualGaussianWeylLaw C Phi.X Phi.Y) (hCP : Phi.Physical)
    (ht : 0 < Matrix.det Phi.X) (hd : 0 < Matrix.det Phi.Y) :
    HasJointMomentLaw C Phi.X Phi.Y := by
  rw [actual_regular_gaussian_eq_constructed C Phi hC hCP ht hd]
  exact regular_gaussian_channel_moment_law _ _ _ _ _ _

end Mukanov.Bosonic

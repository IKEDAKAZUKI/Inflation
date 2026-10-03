import Mukanov.Bosonic.LossAmplifierChannel
import Mukanov.QSI.NoiseCP
import Mukanov.Gaussian.PositiveCanonicalization

/-! Construct the canonical isotropic core from the manuscript's ORIGINAL
matrix exponential and ORIGINAL diffusion integral. This core has response
sqrt(det X) I and noise sqrt(det Y) I; it is not the anisotropic QSI channel.
Actual Gaussian conjugating unitaries are still required to realize X,Y. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder
namespace Mukanov.Bosonic
open FockTraceClass

/-- Extract the scalar CP bound from the actual microscopic CP matrix theorem. -/
theorem qsi_canonical_cp_bound (mu N : ℝ) (D : Mat2) (hD : D.IsSymm)
    (hN : 0 ≤ N) (hCP : (qsiInfinitesimalCP D).PosSemidef) :
    |1-Real.exp (-3*N)| / 2 ≤ Real.sqrt (Matrix.det (qsiNoise mu N D)) := by
  have h := GaussianChannel1.physical_implies_CPScalar
    (⟨qsiPatchGaussianData mu N D hD⟩ : GaussianChannel1)
    (qsiPatchGaussianData_cp mu N D hD hN hCP)
  simpa only [OneModeGaussianData.CPScalar, OneModeGaussianData.tau,
    OneModeGaussianData.y, qsiPatchGaussianData, Mat2.det, qsiXMatrix_det] using h

/-- An actual all-reference canonical core; the finite-time CP bound is derived. -/
def qsiCanonicalCore (mu N : ℝ) (D : Mat2) (hD : D.IsSymm)
    (hN : 0 ≤ N) (hCP : (qsiInfinitesimalCP D).PosSemidef) : FockChannel ℕ ℕ :=
  canonicalLossAmplifier (Real.exp (-3*N)) (Real.sqrt (Matrix.det (qsiNoise mu N D)))
    (Real.exp_pos _).le (qsi_canonical_cp_bound mu N D hD hN hCP)

/-- No finite-energy, Gaussian, positivity or normalization premise on the input. -/
theorem qsi_canonical_core_weyl (mu N : ℝ) (D : Mat2) (hD : D.IsSymm)
    (hN : 0 ≤ N) (hCP : (qsiInfinitesimalCP D).PosSemidef)
    (T : FockTraceClass ℕ) (xi : WeylSpace) :
    fockTrace (((qsiCanonicalCore mu N D hD hN hCP).map T).val * weyl xi) =
      Complex.exp ((-Real.sqrt (Matrix.det (qsiNoise mu N D)) * ‖xi‖^2 / 2 : ℝ) : ℂ) *
        fockTrace (T.val * weyl (Real.sqrt (Real.exp (-3*N)) • xi)) :=
  canonical_loss_amplifier_weyl _ _ _ _ T xi

/-- The exact zero-time endpoint is the original identity, with no singular branch. -/
theorem qsi_canonical_core_zero (mu : ℝ) (D : Mat2) (hD : D.IsSymm)
    (hCP : (qsiInfinitesimalCP D).PosSemidef) :
    qsiCanonicalCore mu 0 D hD (by norm_num) hCP = FockChannel.identity ℕ := by
  apply FockChannel.eq_of_actual_weyl_action
  intro T xi
  rw [qsi_canonical_core_weyl]
  simp [FockChannel.identity]

/-- Strictly positive original response gives a strictly positive loss parameter. -/
theorem qsi_canonical_loss_positive (mu N : ℝ) (D : Mat2) (hD : D.IsSymm)
    (hN : 0 ≤ N) (hCP : (qsiInfinitesimalCP D).PosSemidef) :
    0 < canonicalLossTransmission (Real.exp (-3*N))
      (Real.sqrt (Matrix.det (qsiNoise mu N D))) ∧
    canonicalLossTransmission (Real.exp (-3*N))
      (Real.sqrt (Matrix.det (qsiNoise mu N D))) ≤ 1 := by
  have h := qsi_canonical_cp_bound mu N D hD hN hCP
  exact ⟨canonical_loss_pos _ _ (Real.exp_pos _) h,
    (canonical_loss_range _ _ (Real.exp_pos _).le h).2⟩

/-- At every strictly positive time CP itself excludes singular zero noise. -/
theorem qsi_canonical_noise_positive (mu N : ℝ) (D : Mat2) (hD : D.IsSymm)
    (hN : 0 < N) (hCP : (qsiInfinitesimalCP D).PosSemidef) :
    0 < Real.sqrt (Matrix.det (qsiNoise mu N D)) := by
  have hc := qsi_canonical_cp_bound mu N D hD hN.le hCP
  have he : Real.exp (-3*N) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have ha : |1-Real.exp (-3*N)| = 1-Real.exp (-3*N) := abs_of_pos (sub_pos.mpr he)
  rw [ha] at hc
  linarith


/-- The original finite-time noise is positive definite, not only PSD. -/
theorem qsi_canonical_noise_posDef (mu N : ℝ) (D : Mat2) (hD : D.IsSymm)
    (hN : 0 < N) (hCP : (qsiInfinitesimalCP D).PosSemidef) :
    (qsiNoise mu N D).PosDef := by
  have hY : (qsiNoise mu N D).PosSemidef :=
    GaussianChannel1.physical_implies_noisePSD (⟨qsiPatchGaussianData mu N D hD⟩ : GaussianChannel1)
      (qsiPatchGaussianData_cp mu N D hD hN.le hCP)
  have hd : 0 < Matrix.det (qsiNoise mu N D) :=
    Real.sqrt_pos.mp (qsi_canonical_noise_positive mu N D hD hN hCP)
  exact hY.posDef_iff_det_ne_zero.mpr hd.ne'

/-- Constructed original-source matrices L,R, with positivity, invertibility,
symplectic identities and exact X,Y reconstruction. No Hilbert implementer is
inferred from these matrix identities alone. -/
theorem qsi_positive_canonicalization (mu N : ℝ) (D : Mat2) (hD : D.IsSymm)
    (hN : 0 < N) (hCP : (qsiInfinitesimalCP D).PosSemidef) :
    let X := qsiXMatrix mu N
    let Y := qsiNoise mu N D
    let L := positiveNoiseLeft Y
    let R := positiveResponseRight X Y
    Y.PosDef ∧ L.PosDef ∧ Matrix.det L = 1 ∧ Matrix.det R = 1 ∧
      L * Mat2.omega * L.transpose = Mat2.omega ∧
      R * Mat2.omega * R.transpose = Mat2.omega ∧
      L * (Real.sqrt (Real.exp (-3*N)) • (1 : Mat2)) * R = X ∧
      L * (Real.sqrt (Matrix.det Y) • (1 : Mat2)) * L.transpose = Y := by
  have hY := qsi_canonical_noise_posDef mu N D hD hN hCP
  have hd : 0 < Matrix.det (qsiNoise mu N D) :=
    Real.sqrt_pos.mp (qsi_canonical_noise_positive mu N D hD hN hCP)
  have ht := qsiXMatrix_det_pos mu N
  refine ⟨hY, positive_noise_left_posDef _ hY.posSemidef hd,
    positive_noise_left_det _ hY.posSemidef hd,
    positive_response_right_det _ _ hY.posSemidef hd ht,
    positive_noise_left_symplectic _ hY.posSemidef hd,
    positive_response_right_symplectic _ _ hY.posSemidef hd ht, ?_,
    positive_noise_reconstruction _ hY.posSemidef hd⟩
  simpa only [qsiXMatrix_det] using
    positive_response_reconstruction _ _ hY.posSemidef hd ht

end Mukanov.Bosonic

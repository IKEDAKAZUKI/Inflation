import Mukanov.Gaussian.EntanglementBreaking

namespace Mukanov

open OneModeGaussianData

/-- One-environment-mode non-EB margin.  Positive margin means the Gaussian
EB threshold lies strictly above the actual invariant noise. -/
noncomputable def oneEnvNonEBMargin (tau nu : ℝ) : ℝ :=
  (1 + |tau|) / 2 - nu * |1 - tau|

/-- If a one-mode dilation has `y = nu |1-tau|`, then Gaussian EB is exactly
nonpositivity of the mixed-environment margin. -/
theorem gaussianEBScalar_iff_oneEnvMargin_nonpos
    (Phi : OneModeGaussianData) {nu : ℝ}
    (hy : Phi.y = nu * |1 - Phi.tau|) :
    Phi.GaussianEBScalar ↔ oneEnvNonEBMargin Phi.tau nu ≤ 0 := by
  unfold OneModeGaussianData.GaussianEBScalar oneEnvNonEBMargin
  rw [hy]
  constructor <;> intro h <;> linarith

/-- Equivalently, failure of the Gaussian EB threshold is positivity of the
one-environment-mode margin. -/
theorem not_gaussianEBScalar_iff_oneEnvMargin_pos
    (Phi : OneModeGaussianData) {nu : ℝ}
    (hy : Phi.y = nu * |1 - Phi.tau|) :
    (¬ Phi.GaussianEBScalar) ↔ 0 < oneEnvNonEBMargin Phi.tau nu := by
  rw [gaussianEBScalar_iff_oneEnvMargin_nonpos Phi hy]
  exact not_le

/-- For a physical one-mode environment (`nu ≥ 1/2`), the absolute-value
margin is equivalent to two polynomial inequalities.  This form is useful for
interval certificates because it contains no square roots or divisions. -/
theorem oneEnvNonEBMargin_pos_iff_linear
    {tau nu : ℝ} (hnu : (1 : ℝ) / 2 ≤ nu) :
    0 < oneEnvNonEBMargin tau nu ↔
      (2 * nu + 1) * tau > 2 * nu - 1 ∧
      (2 * nu - 1) * tau < 2 * nu + 1 := by
  by_cases ht0 : 0 ≤ tau
  · by_cases ht1 : tau ≤ 1
    · rw [oneEnvNonEBMargin, abs_of_nonneg ht0, abs_of_nonneg (sub_nonneg.mpr ht1)]
      constructor <;> intro h
      · constructor <;> nlinarith
      · nlinarith [h.1, h.2]
    · have h1 : 1 < tau := lt_of_not_ge ht1
      rw [oneEnvNonEBMargin, abs_of_nonneg ht0, abs_of_nonpos (sub_nonpos.mpr h1.le)]
      constructor <;> intro h
      · constructor <;> nlinarith
      · nlinarith [h.1, h.2]
  · have htneg : tau < 0 := lt_of_not_ge ht0
    have h1 : tau ≤ 1 := by linarith
    rw [oneEnvNonEBMargin, abs_of_nonpos htneg.le, abs_of_nonneg (sub_nonneg.mpr h1)]
    constructor
    · intro h
      have : False := by nlinarith
      exact this.elim
    · rintro ⟨hleft, _hright⟩
      exfalso
      nlinarith

/-- Regression example from the audit: positive response determinant does not
imply non-EB when the retained environment is mixed. -/
theorem mixed_environment_positive_tau_can_be_EB :
    (1 + |((1 : ℝ) / 5)|) / 2 ≤ (1 : ℝ) * |1 - (1 : ℝ) / 5| := by
  norm_num

/-- In the pure-environment limit the mixed margin reduces to `tau` on the
physically relevant branch `0 ≤ tau ≤ 1`. -/
theorem oneEnvNonEBMargin_pure_eq_tau
    {tau : ℝ} (h0 : 0 ≤ tau) (h1 : tau ≤ 1) :
    oneEnvNonEBMargin tau ((1 : ℝ) / 2) = tau := by
  rw [oneEnvNonEBMargin, abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.mpr h1)]
  ring

end Mukanov

import Mukanov.Gaussian.Channel

namespace Mukanov

open OneModeGaussianData

/-- Criterion-level form of Theorem 1 (`thm:phase_conjugating_eb`).
The all-reference-state semantic closure is kept separate from this scalar
Gaussian layer. -/
theorem phase_conjugating_cp_implies_gaussianEB
    (Φ : OneModeGaussianData)
    (hCP : Φ.CPScalar)
    (hτ : Φ.tau ≤ 0) :
    Φ.GaussianEBScalar := by
  unfold OneModeGaussianData.CPScalar at hCP
  unfold OneModeGaussianData.GaussianEBScalar
  rw [← abs_one_sub_eq_one_add_abs_of_nonpos hτ]
  exact hCP

/-- Paper dilation identity specialized to a pure environment: if
`y = ν |1-τ|` and `ν = 1/2`, then `y = |1-τ|/2`. -/
theorem pure_environment_saturates_cp
    {τ y ν : ℝ}
    (hy : y = ν * |1 - τ|)
    (hν : ν = (1 : ℝ) / 2) :
    y = |1 - τ| / 2 := by
  rw [hy, hν]
  ring

end Mukanov

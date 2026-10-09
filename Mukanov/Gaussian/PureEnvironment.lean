import Mukanov.Gaussian.EntanglementBreaking

namespace Mukanov

open OneModeGaussianData

/-- Equation `eq:pure_eb` at the scalar Gaussian criterion layer.  A pure
one-mode environment has `y = |1-τ|/2`, so EB is equivalent to phase
conjugation (including the rank-changing point τ=0). -/
theorem pure_environment_gaussianEB_iff_nonpos
    (Φ : OneModeGaussianData)
    (hpure : Φ.y = |1 - Φ.tau| / 2) :
    Φ.GaussianEBScalar ↔ Φ.tau ≤ 0 := by
  constructor
  · intro hEB
    by_contra hnonpos
    have hpos : 0 < Φ.tau := lt_of_not_ge hnonpos
    have hstrict : |1 - Φ.tau| < 1 + |Φ.tau| := by
      rw [abs_of_pos hpos]
      rw [abs_lt]
      constructor <;> linarith
    unfold OneModeGaussianData.GaussianEBScalar at hEB
    rw [hpure] at hEB
    linarith
  · intro hnonpos
    have hCP : Φ.CPScalar := by
      unfold OneModeGaussianData.CPScalar
      rw [hpure]
    exact phase_conjugating_cp_implies_gaussianEB Φ hCP hnonpos

end Mukanov

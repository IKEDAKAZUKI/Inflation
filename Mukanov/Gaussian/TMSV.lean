import Mukanov.Gaussian.EntanglementBreaking

namespace Mukanov

open OneModeGaussianData

/-- Finite-energy TMSV PPT threshold after passage through a one-mode
Gaussian channel.  At the threshold level this is the condition for
vanishing logarithmic negativity used in Proposition 3. -/
def FiniteEnergyTMSVZeroLogNeg (Φ : OneModeGaussianData) : Prop :=
  |1 + Φ.tau| / 2 ≤ Φ.y

/-- Proposition 3 at the scalar Gaussian/PPT layer: under complete
positivity, a finite-energy TMSV has zero logarithmic negativity exactly at
the Gaussian entanglement-breaking threshold. -/
theorem finite_energy_tmsv_zero_iff_gaussianEB
    (Φ : OneModeGaussianData)
    (hCP : Φ.CPScalar) :
    FiniteEnergyTMSVZeroLogNeg Φ ↔ Φ.GaussianEBScalar := by
  constructor
  · intro hPPT
    rcases le_total 0 Φ.tau with hτ | hτ
    · unfold FiniteEnergyTMSVZeroLogNeg at hPPT
      unfold OneModeGaussianData.GaussianEBScalar
      have hsum : |1 + Φ.tau| = 1 + |Φ.tau| := by
        rw [abs_of_nonneg hτ, abs_of_nonneg (by linarith)]
      simpa [hsum] using hPPT
    · exact phase_conjugating_cp_implies_gaussianEB Φ hCP hτ
  · intro hEB
    unfold FiniteEnergyTMSVZeroLogNeg
    unfold OneModeGaussianData.GaussianEBScalar at hEB
    have htri := abs_one_add_le_one_add_abs Φ.tau
    linarith

end Mukanov

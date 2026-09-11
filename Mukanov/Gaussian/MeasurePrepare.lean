import Mukanov.Gaussian.CompletePositivity
import Mathlib

namespace Mukanov

open OneModeGaussianData

/-- Preparation-noise share in the constructive one-mode Gaussian
measure-and-prepare decomposition. -/
noncomputable def preparationNoise (Φ : OneModeGaussianData) : Mat2 :=
  (1 / (1 + |Φ.tau|)) • Φ.Y

/-- Measurement-noise share in the constructive one-mode Gaussian
measure-and-prepare decomposition. -/
noncomputable def measurementNoise (Φ : OneModeGaussianData) : Mat2 :=
  (|Φ.tau| / (1 + |Φ.tau|)) • Φ.Y

/-- Appendix A equation `eq:gaussian_measure_prepare_split`: the two noise
shares add exactly to the original Gaussian noise matrix. -/
theorem gaussian_measure_prepare_split (Φ : OneModeGaussianData) :
    preparationNoise Φ + measurementNoise Φ = Φ.Y := by
  have hden : 1 + |Φ.tau| ≠ 0 := by positivity
  ext i j
  simp [preparationNoise, measurementNoise]
  field_simp [hden]
  ring

@[simp] theorem measurementNoise_of_tau_zero
    (Φ : OneModeGaussianData) (hτ : Φ.tau = 0) :
    measurementNoise Φ = 0 := by
  ext i j
  simp [measurementNoise, hτ]

end Mukanov

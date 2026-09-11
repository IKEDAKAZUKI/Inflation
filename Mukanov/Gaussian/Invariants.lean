import Mukanov.Gaussian.Channel
import Mathlib.Tactic

namespace Mukanov

open OneModeGaussianData

theorem gaussian_cp_defect_scalar (Φ : OneModeGaussianData) :
    Mat2.omega - Mat2.mul (Mat2.mul Φ.X Mat2.omega) (Mat2.transpose Φ.X) =
      Mat2.smul (1 - Φ.tau) Mat2.omega := by
  rw [Mat2.mul_omega_mul_transpose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Mat2.omega, Mat2.smul, OneModeGaussianData.tau, Mat2.det] <;> ring

theorem gaussian_eb_defect_scalar (Φ : OneModeGaussianData) :
    Mat2.omega + Mat2.mul (Mat2.mul Φ.X Mat2.omega) (Mat2.transpose Φ.X) =
      Mat2.smul (1 + Φ.tau) Mat2.omega := by
  rw [Mat2.mul_omega_mul_transpose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Mat2.omega, Mat2.smul, OneModeGaussianData.tau, Mat2.det] <;> ring

end Mukanov

import Mukanov.QSI.Drift
import Mathlib.Tactic

namespace Mukanov

/-- Symmetric microscopic diffusion matrix used in the QSI Lyapunov equation. -/
def qsiDiffusionMatrix (d11 d12 d22 : ℝ) : Mat2 :=
  Mat2.ofEntries d11 d12 d12 d22

/-- Closed stationary solution of `A Σ + Σ Aᵀ + D = 0` for `μ ≠ 0`.
This is the exact algebraic formula used by the manuscript's QSI normalization. -/
noncomputable def qsiStationaryCovariance
    (mu d11 d12 d22 : ℝ) : Mat2 :=
  Mat2.ofEntries
    ((d22 + (mu ^ 2 + 9) * d11 + 6 * d12) / (6 * mu ^ 2))
    (-d11 / 2)
    (-d11 / 2)
    ((d22 + mu ^ 2 * d11) / 6)

@[simp] theorem qsiDiffusionMatrix_isSymm (d11 d12 d22 : ℝ) :
    (qsiDiffusionMatrix d11 d12 d22).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qsiDiffusionMatrix, Mat2.ofEntries, Matrix.transpose_apply]

@[simp] theorem qsiStationaryCovariance_isSymm (mu d11 d12 d22 : ℝ) :
    (qsiStationaryCovariance mu d11 d12 d22).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qsiStationaryCovariance, Mat2.ofEntries, Matrix.transpose_apply]

/-- Exact stationary Lyapunov identity. -/
theorem qsiStationaryCovariance_lyapunov
    {mu d11 d12 d22 : ℝ} (hmu : mu ≠ 0) :
    qsiDrift mu * qsiStationaryCovariance mu d11 d12 d22 +
      qsiStationaryCovariance mu d11 d12 d22 * (qsiDrift mu).transpose +
      qsiDiffusionMatrix d11 d12 d22 = 0 := by
  have hAt : (qsiDrift mu).transpose =
      Mat2.ofEntries 0 (-(mu ^ 2)) 1 (-3) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [qsiDrift, Mat2.ofEntries, Mat2.transpose, Matrix.transpose_apply]
  rw [hAt]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qsiDrift, qsiStationaryCovariance, qsiDiffusionMatrix,
      Mat2.ofEntries, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp [hmu] <;> ring

end Mukanov

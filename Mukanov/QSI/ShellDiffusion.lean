import Mukanov.QSI.StationaryPhysical
import Mukanov.Gaussian.TwoByTwoPSD

namespace Mukanov
open Filter Topology Set
open scoped Matrix.Norms.L2Operator ComplexOrder

/-- Shell diffusion from two complex mode amplitudes, with the paper's factor 3. -/
noncomputable def qsiShellQQ (phi : ℂ) : ℝ := 3 * Complex.normSq phi
noncomputable def qsiShellQP (phi pi : ℂ) : ℝ := 3 * (star phi * pi).re
noncomputable def qsiShellPP (pi : ℂ) : ℝ := 3 * Complex.normSq pi
noncomputable def qsiShellDiffusion (phi pi : ℂ) : Mat2 :=
  qsiDiffusionMatrix (qsiShellQQ phi) (qsiShellQP phi pi) (qsiShellPP pi)

/-- The real Gram determinant is the squared symplectic Wronskian. -/
theorem complex_shell_gram_determinant (phi pi : ℂ) :
    Complex.normSq phi * Complex.normSq pi - (star phi * pi).re ^ 2 =
      (star phi * pi).im ^ 2 := by
  simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

theorem qsiShellDiffusion_det (phi pi : ℂ) :
    Matrix.det (qsiShellDiffusion phi pi) = 9 * (star phi * pi).im ^ 2 := by
  have h := complex_shell_gram_determinant phi pi
  unfold qsiShellDiffusion qsiDiffusionMatrix
  rw [Matrix.det_fin_two]
  change (3 * Complex.normSq phi) * (3 * Complex.normSq pi) -
    (3 * (star phi * pi).re) * (3 * (star phi * pi).re) = _
  nlinarith only [h]

/-- Normalized shell modes saturate the diffusion determinant, not stationary purity. -/
theorem qsiShellDiffusion_det_normalized {phi pi : ℂ}
    (hW : (star phi * pi).im ^ 2 = (1/4 : ℝ)) :
    Matrix.det (qsiShellDiffusion phi pi) = (9/4 : ℝ) := by
  rw [qsiShellDiffusion_det, hW]
  norm_num

theorem qsiShellDiffusion_isSymm (phi pi : ℂ) : (qsiShellDiffusion phi pi).IsSymm :=
  qsiDiffusionMatrix_isSymm _ _ _

/-- CP is derived from mode amplitudes and their Wronskian bound. No finite-time
CP, diffusion positivity, or stationary covariance is assumed. -/
theorem qsiShellDiffusion_cp {phi pi : ℂ}
    (hW : (1/4 : ℝ) ≤ (star phi * pi).im ^ 2) :
    (qsiInfinitesimalCP (qsiShellDiffusion phi pi)).PosSemidef := by
  apply hermitian_fin2_posSemidef_of_trace_det_nonneg
  · change (qsiInfinitesimalCP (qsiShellDiffusion phi pi)).conjTranspose = _
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [qsiInfinitesimalCP, qsiShellDiffusion, qsiDiffusionMatrix,
        Mat2.ofEntries, complexify2, Mat2.omega, Matrix.conjTranspose_apply] <;> ring
  · simp [qsiInfinitesimalCP, qsiShellDiffusion, qsiDiffusionMatrix,
      Mat2.ofEntries, complexify2, Mat2.omega, Matrix.trace, Fin.sum_univ_two,
      qsiShellQQ, qsiShellPP]
    nlinarith [Complex.normSq_nonneg phi, Complex.normSq_nonneg pi]
  · change 0 ≤ Matrix.det (qsiInfinitesimalCP (qsiDiffusionMatrix
      (qsiShellQQ phi) (qsiShellQP phi pi) (qsiShellPP pi)))
    rw [qsiInfinitesimalCP_det]
    have hh : 0 ≤ Matrix.det (qsiShellDiffusion phi pi) - 9/4 := by
      rw [qsiShellDiffusion_det]
      linarith
    exact_mod_cast hh

/-- The actual finite-time QSI channel matrix for normalized microscopic modes. -/
theorem qsiShell_finite_time_cp {phi pi : ℂ}
    (hW : (star phi * pi).im ^ 2 = (1/4 : ℝ)) (mu N : ℝ) (hN : 0 ≤ N) :
    IsGaussianCP (qsiPatchGaussianData mu N (qsiShellDiffusion phi pi)
      (qsiShellDiffusion_isSymm phi pi)) :=
  qsiPatchGaussianData_cp mu N _ _ hN (qsiShellDiffusion_cp hW.ge)

/-- Actual integrated-noise relaxation and stationary uncertainty from shell modes. -/
theorem qsiShell_stationary_limit {mu : ℝ} (hmu : 0 < mu) (hl : mu < 3/2)
    {phi pi : ℂ} (hW : (star phi * pi).im ^ 2 = (1/4 : ℝ)) :
    Tendsto (fun N => qsiNoise mu N (qsiShellDiffusion phi pi)) atTop
      (𝓝 (qsiStationaryCovariance mu (qsiShellQQ phi) (qsiShellQP phi pi) (qsiShellPP pi))) ∧
    IsQuantumCovariance (qsiStationaryCovariance mu
      (qsiShellQQ phi) (qsiShellQP phi pi) (qsiShellPP pi)) :=
  ⟨qsiNoise_tendsto_stationary hmu hl _ _ _,
    qsiStationary_uncertainty hmu hl (qsiShellDiffusion_cp hW.ge)⟩

end Mukanov

import Mukanov.Paper.GlobalCompletion
import Mukanov.QSI.ShellDiffusion

namespace Mukanov
open Filter Topology Set
open scoped Matrix.Norms.L2Operator ComplexOrder

/-- A normalized microscopic shell fixes the unique actual Gaussian threshold. -/
theorem qsiShell_unique_threshold {mu : ℝ} (hmu : 0 < mu) (hl : mu < 3/2)
    {phi pi : ℂ} (hW : (star phi * pi).im ^ 2 = (1/4 : ℝ)) :
    ∃! N : ℝ, 0 < N ∧
      qsiEBWitness mu (qsiShellQQ phi) (qsiShellQP phi pi) (qsiShellPP pi) N = 0 :=
  qsi_gaussian_threshold_unique hmu hl (qsiShellDiffusion_cp hW.ge)

/-- Exact Gaussian EB time set for the diffusion constructed from shell modes.
The operator-level all-reference EB theorem is not part of this matrix statement. -/
theorem qsiShell_eb_times {mu : ℝ} (hmu : 0 < mu) (hl : mu < 3/2)
    {phi pi : ℂ} (hW : (star phi * pi).im ^ 2 = (1/4 : ℝ)) :
    ∃ T > 0,
      {N : ℝ | 0 ≤ N ∧ (qsiPatchGaussianData mu N (qsiShellDiffusion phi pi)
        (qsiShellDiffusion_isSymm phi pi)).GaussianEBScalar} = Ici T ∧
      sInf {N : ℝ | 0 ≤ N ∧ (qsiPatchGaussianData mu N (qsiShellDiffusion phi pi)
        (qsiShellDiffusion_isSymm phi pi)).GaussianEBScalar} = T :=
  qsi_gaussianEB_times hmu hl (qsiShellDiffusion_cp hW.ge)

end Mukanov

namespace Mukanov.PaperSpecV15
open Filter Topology Set
open scoped Matrix.Norms.L2Operator ComplexOrder

/-- Independent raw boundary data, one global flow, all positive preparation
surfaces and quantitative vacuum-like preparation convergence. -/
def GlobalMSBoundary : Prop :=
  ∀ r massRatio xStar ell : ℝ, r ≠ 0 → 0 < ell → ell ≤ xStar →
  ∃ W : ℝ → Mat4, ∃ N : ℝ → PositiveModes,
    RawPositiveFrequencyBoundary r (massRatio^2 + r^2) xStar ell 0 N ∧
    (∀ x > 0, HasDerivAt W (msGenerator x r (massRatio^2 + r^2) * W x) x) ∧
    (∀ M : ℝ → PositiveModes,
      RawPositiveFrequencyBoundary r (massRatio^2 + r^2) xStar ell 0 M →
      ∀ x > 0, M x = N x) ∧
    (∀ x > 0, (covariance4Uncertainty (modeCovariance (N x))).PosSemidef) ∧
    (∀ x > 0, ∀ t > 0, fundamentalFlow W x t * modeCovariance (N t) *
      (fundamentalFlow W x t).transpose = modeCovariance (N x)) ∧
    (∀ VE : Mat2, IsQuantumCovariance VE → ∀ x > 0, ∀ t > 0,
      (msGaussianCPMatrix (systemBlock (fundamentalFlow W x t))
        (environmentBlock (fundamentalFlow W x t)) VE).PosSemidef) ∧
    (∀ x > 0, ∀ t > 0,
      IsQuantumCovariance (block22 (modeCovariance (N t))) ∧
      (msGaussianCPMatrix (systemBlock (fundamentalFlow W x t))
        (environmentBlock (fundamentalFlow W x t)) (block22 (modeCovariance (N t)))).PosSemidef) ∧
    (∀ (Sigma : ℝ → Mat4) (eps : ℝ → ℝ),
      (∀ t ≥ ell, ‖Sigma t - (1/2 : ℝ) • (1 : Mat4)‖ ≤ eps t) →
      Tendsto eps atTop (𝓝 0) → ∀ x > 0,
      ∃ C b : ℝ, 0 ≤ C ∧ 0 < b ∧
        (∀ t ≥ b, ‖fundamentalFlow W x t * Sigma t * (fundamentalFlow W x t).transpose -
          modeCovariance (N x)‖ ≤ C * ((msPhysicalUVData r massRatio xStar ell).epsUV t + eps t)) ∧
        Tendsto (fun t => fundamentalFlow W x t * Sigma t * (fundamentalFlow W x t).transpose)
          atTop (𝓝 (modeCovariance (N x))))

theorem globalMSBoundary_checked : GlobalMSBoundary := by
  intro r massRatio xStar ell hr he hs
  obtain ⟨W, N, hd, hsy, ht, hn, _hcov, hphys, htrans, hcp⟩ :=
    ms_global_boundary_exists (m2 := massRatio^2 + r^2) hr he hs
  refine ⟨W, N, hn, hd, ?_, hphys, htrans, hcp, ?_, ?_⟩
  · intro M hm x hx
    exact ms_global_raw_boundary_unique hr he hs hm hn x hx
  · intro x hx t ht0
    have hE := quantum_covariance_entropy_marginal (hphys t ht0)
    exact ⟨hE, hcp _ hE x hx t ht0⟩
  · intro Sigma eps hIn hEps x hx
    exact ms_global_state_bound hr he hs hd hsy ht hn Sigma eps hIn hEps x hx

/-- Shell normalization is supplied as a mode Wronskian identity, not as CP. -/
def ShellQSI : Prop := ∀ (mu : ℝ), 0 < mu → mu < 3/2 →
  ∀ phi pi : ℂ, (star phi * pi).im ^ 2 = (1/4 : ℝ) →
    Matrix.det (qsiShellDiffusion phi pi) = (9/4 : ℝ) ∧
    (∀ N ≥ 0, IsGaussianCP (qsiPatchGaussianData mu N (qsiShellDiffusion phi pi)
      (qsiShellDiffusion_isSymm phi pi))) ∧
    IsQuantumCovariance (qsiStationaryCovariance mu
      (qsiShellQQ phi) (qsiShellQP phi pi) (qsiShellPP pi)) ∧
    (∃! N : ℝ, 0 < N ∧ qsiEBWitness mu
      (qsiShellQQ phi) (qsiShellQP phi pi) (qsiShellPP pi) N = 0) ∧
    (∃ T > 0, {N : ℝ | 0 ≤ N ∧
      (qsiPatchGaussianData mu N (qsiShellDiffusion phi pi)
        (qsiShellDiffusion_isSymm phi pi)).GaussianEBScalar} = Ici T)

theorem shellQSI_checked : ShellQSI := by
  intro mu hmu hl phi pi hW
  obtain ⟨T, hT, hset, _hinf⟩ := qsiShell_eb_times hmu hl hW
  exact ⟨qsiShellDiffusion_det_normalized hW,
    fun N hN => qsiShell_finite_time_cp hW mu N hN,
    (qsiShell_stationary_limit hmu hl hW).2,
    qsiShell_unique_threshold hmu hl hW, T, hT, hset⟩

end Mukanov.PaperSpecV15

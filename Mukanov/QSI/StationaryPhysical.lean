import Mukanov.QSI.Relaxation
import Mukanov.Gaussian.Covariance

namespace Mukanov
open Filter Topology
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

noncomputable def qsiCPPair (p : Mat2 × Mat2) : CMat2 :=
  complexify2 p.1 + (Complex.I/2) •
    complexify2 (Mat2.omega - p.2*Mat2.omega*p.2.transpose)

lemma qsiCPPair_continuous : Continuous qsiCPPair := by
  unfold qsiCPPair complexify2 Mat2.transpose
  fun_prop

/-- The covariance uncertainty cone is closed under a vanishing-response limit. -/
theorem covariance_physical_of_cp_limit {Y X : ℝ → Mat2} {S : Mat2}
    (hY : Tendsto Y atTop (𝓝 S)) (hX : Tendsto X atTop (𝓝 (0 : Mat2)))
    (hCP : ∀ᶠ t in atTop, (qsiCPPair (Y t, X t)).PosSemidef) :
    IsQuantumCovariance S := by
  have hp := (qsiCPPair_continuous.tendsto (S, (0 : Mat2))).comp (hY.prodMk_nhds hX)
  have hz : qsiCPPair (S, (0 : Mat2)) = covarianceUncertaintyMatrix S := by
    simp [qsiCPPair, covarianceUncertaintyMatrix, Mat2.transpose]
  rw [hz] at hp
  have hn : ∀ᶠ t in atTop, (0 : CMat2) ≤ qsiCPPair (Y t, X t) :=
    hCP.mono (fun _ ht => ht.nonneg)
  apply Matrix.nonneg_iff_posSemidef.mp
  exact ge_of_tendsto hp hn

/-- Stationary uncertainty follows from actual relaxation and finite-time CP. -/
theorem qsiStationary_uncertainty {mu a b c : ℝ} (hmu : 0 < mu) (hl : mu < 3/2)
    (hCP : (qsiInfinitesimalCP (qsiDiffusionMatrix a b c)).PosSemidef) :
    IsQuantumCovariance (qsiStationaryCovariance mu a b c) := by
  apply covariance_physical_of_cp_limit
    (qsiNoise_tendsto_stationary hmu hl a b c) (qsiXMatrix_tendsto_zero hmu hl)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with N hN
  have hh := qsiPatchGaussianData_cp mu N (qsiDiffusionMatrix a b c)
    (qsiDiffusionMatrix_isSymm a b c) hN hCP
  exact hh

end Mukanov

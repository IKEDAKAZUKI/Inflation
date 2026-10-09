import Mukanov.MS.BDTail
import Mukanov.QSI.StationaryPhysical
import Mukanov.Paper.ReviewV12Spec
import Mukanov.Paper.ActualResponseSpec

namespace Mukanov.PaperSpecV13
open Filter Topology Set
open scoped Matrix.Norms.L2Operator ComplexOrder

/-- The physical entropy mass includes the squared turn coupling. -/
def ConcreteMSKernel : Prop :=
  ∀ r massRatio xStar ell : ℝ, r ≠ 0 → 0 < ell → ell ≤ xStar →
    UVHypotheses (msPhysicalUVData r massRatio xStar ell) ell
      (msMultiplierConstant r (massRatio^2+r^2) ell)

theorem concreteMSKernel_checked : ConcreteMSKernel := by
  intro r massRatio xStar ell hr he hs
  exact msUV_hypotheses hr he hs

/-- The independent mode specification has an inhabitant for the concrete model. -/
def ConcreteMSBoundaryExists : Prop :=
  ∀ r m2 xStar ell : ℝ, r ≠ 0 → 0 < ell → ell ≤ xStar →
    ∃ M : ℝ → PositiveModes, PositiveFrequencyBoundary
      (fun x => (msUVData r m2 xStar ell).KoscRot x +
        (msUVData r m2 xStar ell).KremRot x) (msTailCutoff r ell) M

theorem concreteMSBoundaryExists_checked : ConcreteMSBoundaryExists := by
  intro r m2 xStar ell hr he hs
  exact ⟨_, msCanonical_positiveFrequency (m2 := m2) hr he hs⟩

/-- The independent boundary data, not a named vacuum definition, identifies the covariance. -/
def ConcreteMSBoundaryCovariance : Prop :=
  ∀ (r m2 xStar ell : ℝ) (hr : r ≠ 0) (he : 0 < ell) (hs : ell ≤ xStar)
    (M : ℝ → PositiveModes),
    PositiveFrequencyBoundary (fun x => (msUVData r m2 xStar ell).KoscRot x +
      (msUVData r m2 xStar ell).KremRot x) (msTailCutoff r ell) M →
    ∀ x > msTailCutoff r ell,
      modeCovariance (complexify4 ((msUVData r m2 xStar ell).rawFrame x)*M x) =
        symplecticVacuumCovariance (msCanonicalW (m2 := m2) hr he hs x)

theorem concreteMSBoundaryCovariance_checked : ConcreteMSBoundaryCovariance := by
  intro r m2 xStar ell hr he hs M hM x hx
  exact ms_boundary_raw_covariance hr he hs hM hx

/-- A finite final scale and actual response limits are conclusions, not assumptions. -/
def ConcreteMSNonconvergence : Prop :=
  ∀ (r m2 xStar ell : ℝ) (hr : r ≠ 0) (he : 0 < ell) (hs : ell ≤ xStar),
    ∃ x > msTailCutoff r ell,
      ¬ ∃ L, Tendsto (flowResponse (msCanonicalW (m2 := m2) hr he hs) x) atTop (𝓝 L)

theorem concreteMSNonconvergence_checked : ConcreteMSNonconvergence := by
  intro r m2 xStar ell hr he hs
  obtain ⟨x, hxa, _, _, _, _, hn⟩ := ms_state_channel_separation (m2 := m2) hr he hs
  exact ⟨x, hxa, hn⟩

/-- Actual relaxation and uncertainty, with no stationary positivity assumption. -/
def QSIStationaryLimit : Prop :=
  ∀ (mu a b c : ℝ), 0 < mu → mu < 3/2 →
    (qsiInfinitesimalCP (qsiDiffusionMatrix a b c)).PosSemidef →
    Tendsto (qsiXMatrix mu) atTop (𝓝 (0 : Mat2)) ∧
    Tendsto (fun N => qsiNoise mu N (qsiDiffusionMatrix a b c)) atTop
      (𝓝 (qsiStationaryCovariance mu a b c)) ∧
    IsQuantumCovariance (qsiStationaryCovariance mu a b c)

theorem qsiStationaryLimit_checked : QSIStationaryLimit := by
  intro mu a b c hmu hl hCP
  exact ⟨qsiXMatrix_tendsto_zero hmu hl, qsiNoise_tendsto_stationary hmu hl a b c,
    qsiStationary_uncertainty hmu hl hCP⟩

/-- Fixed-parameter ultraviolet rate of the raw covariance. -/
def ConcreteMSBDTail : Prop :=
  ∀ (r m2 xStar ell : ℝ) (hr : r ≠ 0) (he : 0 < ell) (hs : ell ≤ xStar),
    Asymptotics.IsBigO atTop
      (fun x => symplecticVacuumCovariance (msCanonicalW (m2 := m2) hr he hs x) -
        (1/2 : ℝ) • (1 : Mat4)) (fun x : ℝ => x⁻¹)

theorem concreteMSBDTail_checked : ConcreteMSBDTail := by
  intro r m2 xStar ell hr he hs
  exact ms_bd_covariance_isBigO hr he hs

end Mukanov.PaperSpecV13

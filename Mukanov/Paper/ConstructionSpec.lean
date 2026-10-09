import Mukanov.Gaussian.ConstructedCovariance
import Mukanov.Analysis.VolterraHalfLineUnique

namespace Mukanov.PaperConstructionSpec
open MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator ComplexOrder

/-- Independent statement of the matrix uncertainty condition. -/
def ConstructedCovariancePhysical : Prop :=
  ∀ W : Mat4, IsPaperSymplectic W →
    ((1 / 2 : ℝ) • (W * W.transpose)).PosSemidef ∧
    (covariance4Uncertainty ((1 / 2 : ℝ) • (W * W.transpose))).PosSemidef

theorem constructedCovariancePhysical_checked : ConstructedCovariancePhysical := by
  intro W hW
  exact ⟨symplecticVacuumCovariance_psd W, symplecticVacuum_uncertainty hW⟩

/-- A flow identity must follow from the original initial-value equation. -/
def InitialValueIdentification : Prop :=
  ∀ (F K G : ℝ → Mat4) (a y : ℝ),
    (∀ x ∈ Ioi a, HasDerivAt F (K x * F x) x) →
    (∀ x ∈ Ioi a, IsPaperSymplectic (F x)) →
    (∀ x ∈ Ioi a, (K x).transpose * omega4 + omega4 * K x = 0) →
    (∀ x ∈ Ioi a, HasDerivAt G (K x * G x) x) →
    a < y → G y = 1 → ∀ x ∈ Ioi a, G x = F x * (F y)⁻¹

theorem initialValueIdentification_checked : InitialValueIdentification := by
  intro F K G a y hF hs hK hG hy hi
  exact fundamentalFlow_eq_of_ode hF hs hK hG hy hi

/-- Pure covariance transport, without asserting an unproved BD identification. -/
def SurfaceConsistency : Prop :=
  ∀ (F : ℝ → Mat4) (x y : ℝ), IsPaperSymplectic (F y) →
    (F x * (F y)⁻¹) * ((1 / 2 : ℝ) • (F y * (F y).transpose)) *
      (F x * (F y)⁻¹).transpose = (1 / 2 : ℝ) • (F x * (F x).transpose)

theorem surfaceConsistency_checked : SurfaceConsistency := by
  intro F x y hy
  exact fundamentalFlow_covariance_consistency F x y hy

end Mukanov.PaperConstructionSpec

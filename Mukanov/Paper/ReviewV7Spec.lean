import Mukanov.Gaussian.MeasurePrepareMatrices
import Mukanov.Gaussian.PureEnvironmentTail
import Mukanov.Analysis.CovariancePerturbation
import Mukanov.Analysis.VolterraConstruction
import Mukanov.Persistent.UVConstruction
import Mukanov.QSI.ResponseDeterminant

namespace Mukanov.PaperSpecV7
open MeasureTheory Set Filter Topology
open scoped Matrix.Norms.L2Operator ComplexOrder

/-- Fixed expected matrix statements, independent of a semantic EB predicate. -/
def PreparationPSD : Prop :=
  ∀ Phi : GaussianChannel1, Phi.Physical →
    Phi.toOneModeGaussianData.GaussianEBScalar →
    (complexify2 (preparationNoise Phi.toOneModeGaussianData) +
      (Complex.I / 2) • complexify2 Mat2.omega).PosSemidef

theorem preparationPSD_checked : PreparationPSD :=
  MeasurePrepareMatrices.preparation_uncertainty_psd

def MeasurementPSD : Prop :=
  ∀ Phi : GaussianChannel1, Phi.Physical →
    Phi.toOneModeGaussianData.GaussianEBScalar →
    (complexify2 (measurementNoise Phi.toOneModeGaussianData) -
      (Complex.I / 2) • complexify2 (Phi.X * Mat2.omega * Phi.X.transpose)).PosSemidef

theorem measurementPSD_checked : MeasurementPSD :=
  MeasurePrepareMatrices.measurement_uncertainty_psd

def SymplecticInverseError : Prop :=
  ∀ F : Mat4, IsPaperSymplectic F → ‖F⁻¹ - 1‖ = ‖F - 1‖

theorem symplecticInverseError_checked : SymplecticInverseError := by
  intro F hF
  exact paperSymplectic_inverse_error_norm hF

/-- Neither existence nor a quantitative bound is a premise of this spec. -/
def NormalizedVolterra : Prop :=
  ∀ L : ℝ → Mat4, Integrable L →
    ∃! Z : MatrixBCF,
      (∀ x, Z x = 1 - ∫ u in Ioi x, L u * Z u) ∧
      Tendsto (fun x => Z x) atTop (𝓝 (1 : Mat4)) ∧
      (∀ x, ‖Z x - 1‖ ≤ Real.exp (∫ u in Ioi x, ‖L u‖) - 1)

theorem normalizedVolterra_checked : NormalizedVolterra :=
  volterra_normalized_exists_unique

def ActualQSIDeterminant : Prop :=
  ∀ mu N : ℝ, Matrix.det (qsiXMatrix mu N) = Real.exp (-3 * N)

theorem actualQSIDeterminant_checked : ActualQSIDeterminant := qsiXMatrix_det

def PureEnvironmentQuadratic : Prop :=
  ∀ VS C VE : Mat2, VE.IsSymm → IsQuantumCovariance VE →
    msJointCovariance VS C VE * omega4 * msJointCovariance VS C VE = (1 / 4 : ℝ) • omega4 →
    0 ≤ environmentSymplecticEigenvalue VE - 1 / 2 ∧
    environmentSymplecticEigenvalue VE - 1 / 2 ≤
      ‖msJointCovariance VS C VE - (1 / 2 : ℝ) • (1 : Mat4)‖ ^ 2

theorem pureEnvironmentQuadratic_checked : PureEnvironmentQuadratic :=
  pure_environment_quadratic_tail_bound

/-- This is the manuscript's weaker linear estimate, not a replacement claim. -/
def CovarianceLinearError : Prop :=
  ∀ W F E : Mat4, IsPaperSymplectic F → ‖F - 1‖ ≤ 1 →
    ∀ eps : ℝ, ‖E‖ ≤ eps →
    ‖W * F⁻¹ * ((1 / 2 : ℝ) • (1 : Mat4) + E) * (F⁻¹).transpose * W.transpose -
      (1 / 2 : ℝ) • (W * W.transpose)‖ ≤
      ‖W‖ ^ 2 * ((3 / 2 : ℝ) * ‖F - 1‖ + 4 * eps)

theorem covarianceLinearError_checked : CovarianceLinearError := by
  intro W F E hF hs eps hE
  exact symplectic_covariance_linear_error_bound W F E hF hs hE

end Mukanov.PaperSpecV7

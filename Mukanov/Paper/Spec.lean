import Mukanov.Gaussian.TMSVOutput
import Mukanov.Gaussian.TMSV
import Mukanov.Gaussian.EnvironmentMargin
import Mukanov.MS.ChannelDictionary
import Mukanov.Persistent.UVStateChannel
import Mukanov.QSI.StationaryCovariance

namespace Mukanov.PaperSpec

open Mukanov
open OneModeGaussianData
open scoped Matrix.Norms.L2Operator ComplexOrder

/-- Independent expected type for the one-mode CP reduction. -/
def OneModeCPReduction : Prop :=
  ∀ Φ : GaussianChannel1,
    Φ.Physical ↔ Φ.Y.PosSemidef ∧ Φ.toOneModeGaussianData.CPScalar

theorem oneModeCPReduction_checked : OneModeCPReduction := by
  intro Φ
  exact GaussianChannel1.physical_iff_noisePSD_and_CPScalar Φ

/-- Expected block identity for a correlated reference trajectory. -/
def CorrelatedTrajectoryBlock : Prop :=
  ∀ A B C D sigmaS Cse sigmaE : Mat2,
    block11
      (fromBlocks A B C D * msJointCovariance sigmaS Cse sigmaE *
        (fromBlocks A B C D).transpose) =
      A * sigmaS * A.transpose + B * sigmaE * B.transpose +
        msInitialCrossContribution A B Cse

theorem correlatedTrajectoryBlock_checked : CorrelatedTrajectoryBlock := by
  intro A B C D sigmaS Cse sigmaE
  exact ms_correlated_system_covariance A B C D sigmaS Cse sigmaE

/-- Expected block identity for the product replacement channel. -/
def ReplacementChannelBlock : Prop :=
  ∀ A B C D sigmaS sigmaE : Mat2,
    block11
      (fromBlocks A B C D * msJointCovariance sigmaS 0 sigmaE *
        (fromBlocks A B C D).transpose) =
      msOutputCovariance A B sigmaS sigmaE

theorem replacementChannelBlock_checked : ReplacementChannelBlock := by
  intro A B C D sigmaS sigmaE
  exact ms_product_replacement_system_covariance A B C D sigmaS sigmaE

/-- Expected positive-energy TMSV Schur identity. -/
def TMSVSchurIdentity : Prop :=
  ∀ (Φ : OneModeGaussianData) (n : ℝ), 0 < n →
    tmsvPPTSchur Φ n = plusSymplecticDefectMatrix Φ

theorem tmsvSchurIdentity_checked : TMSVSchurIdentity := by
  intro Φ n hn
  exact tmsv_ppt_schur_eq_plusDefectMatrix Φ hn

/-- The oscillatory primitive is the certified improper integral, not free data. -/
def OscillatoryPrimitiveSpec : Prop :=
  ∀ (d : UVKernelData) (xMin cK x : ℝ), UVHypotheses d xMin cK → xMin ≤ x →
    HasImproperIntegralAtTop d.KoscRot x (d.P x)

theorem oscillatoryPrimitive_checked : OscillatoryPrimitiveSpec := by
  intro d xMin cK x h hx
  exact oscillatoryPrimitive_hasImproperIntegral h hx

/-- Quantitative Theorem-2 conclusion type. Construction from MS hypotheses
remains a separate proof obligation; this definition prevents weakening it to
mere qualitative convergence. -/
def UVQuantitativeConclusionShape
    (d : UVKernelData) (sc : PersistentPropagatorData) (x : ℝ) : Prop :=
  ∃ C Cσ x0min : ℝ, 0 ≤ C ∧ 0 ≤ Cσ ∧
    ∀ x0 ≥ x0min,
      |sc.responseDet x (x0 * Real.exp (logPreparationPeriod d.rInf)) -
          sc.responseDet x x0| +
        |sc.noiseDet x (x0 * Real.exp (logPreparationPeriod d.rInf)) -
          sc.noiseDet x x0| ≤ C * d.epsUV x0 ∧
      ‖sc.covariance x x0 - sc.limitCovariance x‖ ≤
        Cσ * (d.epsUV x0 + sc.epsIn x0)

theorem uvConclusion_shape_checked
    {d : UVKernelData} {sc : PersistentPropagatorData} {x : ℝ}
    (h : UVStateChannelConclusion d sc x) :
    UVQuantitativeConclusionShape d sc x := h.quantitativeBounds

/-- Mixed-environment non-EB certification must use the invariant margin. -/
def MixedEnvironmentMarginSpec : Prop :=
  ∀ tau nu : ℝ, (1 : ℝ) / 2 ≤ nu →
    (0 < oneEnvNonEBMargin tau nu ↔
      (2 * nu + 1) * tau > 2 * nu - 1 ∧
      (2 * nu - 1) * tau < 2 * nu + 1)

theorem mixedEnvironmentMargin_checked : MixedEnvironmentMarginSpec := by
  intro tau nu hnu
  exact oneEnvNonEBMargin_pos_iff_linear hnu

/-- Independent full-output determinant specification in manuscript matrix invariants. -/
def FullOutputTMSVDeterminant : Prop :=
  ∀ (Phi : OneModeGaussianData) (n : ℝ), 0 < n →
    Matrix.det (tmsvOutputPTUncertainty Phi n) =
      ((-(n * (n + 1) / 4) *
        ((1 + Matrix.det Phi.X) ^ 2 - 4 * Matrix.det Phi.Y) : ℝ) : ℂ)

theorem fullOutputTMSVDeterminant_checked : FullOutputTMSVDeterminant := by
  intro Phi n hn
  exact tmsvOutputPTUncertainty_det Phi hn

/-- This specification ends at the full PPT matrix, not at quantum-state
separability or trace norm. Those remain separate semantic obligations. -/
def FullOutputTMSVPPT : Prop :=
  ∀ (Phi : GaussianChannel1) (n : ℝ), Phi.Physical → 0 < n →
    ((tmsvOutputPTUncertainty Phi.toOneModeGaussianData n).PosSemidef ↔
      (1 + |Matrix.det Phi.X|) / 2 ≤ Real.sqrt (Matrix.det Phi.Y))

theorem fullOutputTMSVPPT_checked : FullOutputTMSVPPT := by
  intro Phi n hCP hn
  exact tmsvOutputPTUncertainty_psd_iff_gaussianEB Phi hCP hn

/-- Mixed retained environment: genuine full symplecticity and uncertainty
plus externally certified enclosures suffice for a strict non-EB threshold. -/
def MixedEnvironmentCertificate : Prop :=
  ∀ (S : Mat4) (E : Mat2) (hE : E.IsSymm),
    IsPaperSymplectic S → IsQuantumCovariance E →
    (3 : ℝ) / 10 ≤ Matrix.det (systemBlock S) →
    Matrix.det (systemBlock S) ≤ (8 : ℝ) / 25 →
    (1 : ℝ) / 4 ≤ Matrix.det E → Matrix.det E ≤ (251 : ℝ) / 1000 →
    ¬ (msOneModeGaussianData (systemBlock S) (environmentBlock S) E hE).GaussianEBScalar

theorem mixedEnvironmentCertificate_checked : MixedEnvironmentCertificate := by
  intro S E hE hS hQ htlo hthi helo hehi
  exact paperDilation_coarse_not_gaussianEB hS hE hQ htlo hthi helo hehi

/-- Domain-correct derivative specification for the actual conditional tail. -/
def HalfLinePrimitiveDerivative : Prop :=
  ∀ (d : UVKernelData) (a cK x : ℝ), UVHypotheses d a cK →
    ContinuousOn d.KoscRot (Set.Ioi a) → a < x → HasDerivAt d.P (-d.KoscRot x) x

theorem halfLinePrimitiveDerivative_checked : HalfLinePrimitiveDerivative := by
  intro d a cK x h hc hx
  exact oscillatoryPrimitive_derivative_on_domain h hc hx

/-- Positive-base dressing phase specification. -/
def DressingPhaseDerivative : Prop :=
  ∀ (d : UVKernelData) (a cK x : ℝ), UVHypotheses d a cK →
    ContinuousOn (fun u => d.r u / u) (Set.Ioi a) → a < x →
      HasDerivAt d.theta (d.r x / (2 * x)) x

theorem dressingPhaseDerivative_checked : DressingPhaseDerivative := by
  intro d a cK x h hc hx
  exact dressingAngle_derivative_on_domain h hc hx

end Mukanov.PaperSpec

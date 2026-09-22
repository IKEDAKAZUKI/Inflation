import Mukanov.Persistent.L1UVCompletion
import Mukanov.Persistent.RetainedEnvironment

/-! Independent manuscript-facing contracts for the original local-L1/AC
scope and the actual varying BD entropy environment. These do not assert
bosonic operator-level EB, uniform compact-family convergence, or figure values.
-/
namespace Mukanov.PaperSpecV21
open MeasureTheory Set Filter Topology Asymptotics
open scoped Matrix.Norms.L2Operator ComplexOrder

/-- The actual improper primitive, including conditional rather than
absolute convergence of the oscillatory kernel at infinity. -/
def ConditionalPrimitiveRegularity : Prop := ∀ (f : ℝ → Mat4) (a : ℝ),
  LocallyIntervalIntegrableOnIci f a → (∀ x≥a,ImproperIntegrableAtTop f x) →
  LocallyACMatrixOnIoi (improperIntegralAtTop f) a ∧
    (∀ᵐ x,a<x → HasDerivAt (improperIntegralAtTop f) (-f x) x)

theorem conditionalPrimitiveRegularity_checked : ConditionalPrimitiveRegularity := by
  intro f a hf hp
  exact ⟨improperMatrixPrimitive_locallyAC hf hp,improperMatrixPrimitive_ae_derivative hf hp⟩

/-- This independent type deliberately has no Continuous or ContinuousOn
coefficient hypothesis and no supplied fundamental matrix or state limit. -/
def OriginalTheoremTwoL1 : Prop := ∀ (d : UVKernelData) (xMin cK : ℝ),
  UVHypotheses d xMin cK → LocallyIntegrableOn d.rawGenerator (Ioi (0:ℝ)) volume →
  (∀ᵐ t,0<t → (d.rawGenerator t).transpose*omega4+omega4*d.rawGenerator t=0) →
  ∃ W : ℝ → Mat4,
    LocallyACMatrixOnIoi W 0 ∧
    (∀ᵐ t,0<t → HasDerivAt W (d.rawGenerator t*W t) t) ∧
    (∀ t>0,IsPaperSymplectic (W t)) ∧
    Tendsto (fun t => (d.rawFrame t)⁻¹*W t) atTop (𝓝 (1:Mat4)) ∧
    (∀ x>0,(covariance4Uncertainty (symplecticVacuumCovariance (W x))).PosSemidef) ∧
    (∀ (Sigma : ℝ → Mat4) (eps : ℝ → ℝ),
      (∀ t≥xMin,‖Sigma t-(1/2:ℝ) • (1:Mat4)‖ ≤ eps t) →
      Tendsto eps atTop (𝓝 (0:ℝ)) → ∀ x>0,
      ∃ C b : ℝ,0 ≤ C ∧ 0<b ∧
        (∀ t≥b,‖fundamentalFlow W x t*Sigma t*(fundamentalFlow W x t).transpose-
          symplecticVacuumCovariance (W x)‖ ≤ C*(d.epsUV t+eps t)) ∧
        Tendsto (fun t => fundamentalFlow W x t*Sigma t*(fundamentalFlow W x t).transpose)
          atTop (𝓝 (symplecticVacuumCovariance (W x)))) ∧
    (∀ VE : Mat2,VE.PosSemidef → ∀ x>0,
      ∃ C : ℝ,0 ≤ C ∧ ∀ᶠ t in atTop,
        |flowResponse W x (periodShift d.rInf t)-flowResponse W x t|+
        |Matrix.det (flowNoise W VE x (periodShift d.rInf t))-Matrix.det (flowNoise W VE x t)| ≤
          C*d.epsUV t) ∧
    (∀ VE : Mat2,IsQuantumCovariance VE → ∀ x>0,∀ t>0,
      (msGaussianCPMatrix (systemBlock (fundamentalFlow W x t))
        (environmentBlock (fundamentalFlow W x t)) VE).PosSemidef)

theorem originalTheoremTwoL1_checked : OriginalTheoremTwoL1 := by
  intro d xMin cK h hRaw hHam
  exact uv_L1_global_state_channel h hRaw hHam

/-- Uniqueness among all solutions with the original ultraviolet
normalization, not only among the selected piecewise or continuous solutions. -/
def OriginalNormalizedUniqueness : Prop := ∀ (d : UVKernelData) (W V : ℝ → Mat4),
  LocallyACMatrixOnIoi W 0 → LocallyACMatrixOnIoi V 0 →
  (∀ᵐ t,0<t → HasDerivAt W (d.rawGenerator t*W t) t) →
  (∀ᵐ t,0<t → HasDerivAt V (d.rawGenerator t*V t) t) →
  (∀ᵐ t,0<t → (d.rawGenerator t).transpose*omega4+omega4*d.rawGenerator t=0) →
  Tendsto (fun t => (d.rawFrame t)⁻¹*W t) atTop (𝓝 (1:Mat4)) →
  Tendsto (fun t => (d.rawFrame t)⁻¹*V t) atTop (𝓝 (1:Mat4)) → ∀ x>0,W x=V x

theorem originalNormalizedUniqueness_checked : OriginalNormalizedUniqueness := by
  intro d W V hW hV hdW hdV hHam htW htV
  exact uv_L1_normalized_global_unique d hW hV hdW hdV hHam htW htV

/-- The environment here is the actual preparation-dependent entropy block
of independently specified BD modes, not a constant pure or mixed surrogate.
The two preparations have different marginals and share the same global W. -/
def ActualRetainedEnvironment : Prop := ∀ r massRatio xStar ell : ℝ,
  r ≠ 0 → 0<ell → ell ≤ xStar →
  ∃ W : ℝ → Mat4,∃ N : ℝ → PositiveModes,
    RawPositiveFrequencyBoundary r (massRatio^2+r^2) xStar ell 0 N ∧
    (∀ x>0,HasDerivAt W (msGenerator x r (massRatio^2+r^2)*W x) x) ∧
    (∀ M : ℝ → PositiveModes,
      RawPositiveFrequencyBoundary r (massRatio^2+r^2) xStar ell 0 M → ∀ x>0,M x=N x) ∧
    (∀ x>0,∀ t>0,IsQuantumCovariance (modeEnvironment N t) ∧
      (msGaussianCPMatrix (systemBlock (fundamentalFlow W x t))
        (environmentBlock (fundamentalFlow W x t)) (modeEnvironment N t)).PosSemidef) ∧
    modeEnvironmentPeriodError N r =O[atTop] (fun t : ℝ => t⁻¹) ∧
    (∀ x>0,∃ C : ℝ,0 ≤ C ∧ ∀ᶠ t in atTop,
      |flowResponse W x (periodShift r t)-flowResponse W x t|+
      |modeEnvironmentNoiseY W N x (periodShift r t)-modeEnvironmentNoiseY W N x t| ≤
        C*((msPhysicalUVData r massRatio xStar ell).epsUV t+modeEnvironmentPeriodError N r t)) ∧
    (∀ x>0,Tendsto (fun t => |flowResponse W x (periodShift r t)-flowResponse W x t|+
      |modeEnvironmentNoiseY W N x (periodShift r t)-modeEnvironmentNoiseY W N x t|)
      atTop (𝓝 (0:ℝ)))

theorem actualRetainedEnvironment_checked : ActualRetainedEnvironment := by
  intro r massRatio xStar ell hr he hs
  exact ms_actual_retained_BD_periodicity hr he hs

end Mukanov.PaperSpecV21

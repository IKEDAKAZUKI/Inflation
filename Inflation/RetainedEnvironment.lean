import Inflation.Ultraviolet.RetainedEnvironmentPeriodicity
import Inflation.MukhanovSasaki.RetainedEnvironment
import Inflation.Ultraviolet.UniformFamily
import Inflation.Bosonic.RetainedEnvironmentInvariants

/-!
# Retained-environment corollaries

Public statements for the BD replacement channel, its inverse-square marginal
error, its inverse-linear invariant-period error, and uniformly controlled
families. All reference covariances and responses use the same physical flow.
-/
noncomputable section
set_option autoImplicit false
namespace Inflation.Cosmology
open Filter Topology Set
open scoped Matrix.Norms.L2Operator

/-- The period-error bound for a general ultraviolet profile and its Bunch-Davies marginal. -/
theorem retained_environment_periodicity (d : UltravioletData) {a cK : ℝ}
    (h : UltravioletHypotheses d a cK) :
    ∃ W : ℝ → Mat4, ∃ M : ℝ → PositiveModes, StateChannelConclusion d a W M ∧
      Tendsto (retainedEnvironmentEigenvalue W) atTop (𝓝 (1 / 2 : ℝ)) ∧
      Tendsto (fun t => retainedEnvironmentPeriodError W d.rInf t) atTop (𝓝 (0 : ℝ)) ∧
      ∀ x > 0, (∃ C b : ℝ, 0 ≤ C ∧ 0 < b ∧ x ≤ b ∧ ∀ t ≥ b,
        |flowResponse W x (periodShift d.rInf t) - flowResponse W x t| +
          |retainedFlowNoiseAmplitude W x (periodShift d.rInf t) -
            retainedFlowNoiseAmplitude W x t| ≤
          C * (d.epsUV t + retainedEnvironmentPeriodError W d.rInf t)) ∧
        Tendsto (fun t =>
          |flowResponse W x (periodShift d.rInf t) - flowResponse W x t| +
          |retainedFlowNoiseAmplitude W x (periodShift d.rInf t) -
            retainedFlowNoiseAmplitude W x t|) atTop (𝓝 (0 : ℝ)) :=
  ultraviolet_retained_environment d h

/-- Inverse-square environmental rates for the normalized MS reference state. -/
theorem retained_environment_inverse_square (r m : ℝ) (hr : r ≠ 0)
    (W : ℝ → Mat4) (hW : Modulation.NormalizedPhysicalFlow r m W) :
    ∃ K b : ℝ, 0 ≤ K ∧ 0 < b ∧ ∀ t ≥ b,
      (0 ≤ retainedEnvironmentEigenvalue W t - 1 / 2 ∧
        retainedEnvironmentEigenvalue W t - 1 / 2 ≤ K ^ 2 / t ^ 2) ∧
      retainedEnvironmentPeriodError W r t ≤ K ^ 2 / t ^ 2 :=
  Modulation.physical_retained_environment_inverse_square r m hr W hW

/-- The full retained-channel invariant-period error has inverse-linear decay. -/
theorem retained_environment_period_rate (r m : ℝ) (hr : r ≠ 0)
    (W : ℝ → Mat4) (hW : Modulation.NormalizedPhysicalFlow r m W)
    (x : ℝ) (hx : 0 < x) :
    ∃ C b : ℝ, 0 ≤ C ∧ 0 < b ∧ x ≤ b ∧ ∀ t ≥ b,
      |flowResponse W x (periodShift r t) - flowResponse W x t| +
        |retainedFlowNoiseAmplitude W x (periodShift r t) -
          retainedFlowNoiseAmplitude W x t| ≤ C / t :=
  Modulation.physical_retained_environment_period_rate r m hr W hW x hx

/-- Shared constants are chosen before both parameters and observation scales. -/
theorem uniform_environment_periodicity {P : Type*} {K : Set P} {I : Set ℝ}
    {d : P → UVKernelData} {W F : P → ℝ → Mat4} {VE : P → Mat2}
    (h : UniformUVHypotheses K I d W F VE) :
    ∃ C b : ℝ, 0 ≤ C ∧ 0 < b ∧ ∀ p ∈ K, ∀ x ∈ I, ∀ t ≥ b,
      |flowResponse (W p) x (periodShift (d p).rInf t) - flowResponse (W p) x t| +
        |Matrix.det (flowNoise (W p) (VE p) x (periodShift (d p).rInf t)) -
          Matrix.det (flowNoise (W p) (VE p) x t)| ≤ C * (d p).epsUV t :=
  uniform_fixed_environment_periodicity h

end Inflation.Cosmology

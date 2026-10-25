import Inflation

/-! Independent specifications for varying BD environments and uniformly
controlled families, with rank and coupling boundary regressions. -/
noncomputable section
set_option autoImplicit false
namespace InflationRetainedEnvironmentTests
open Inflation Filter Topology Set
open scoped Matrix.Norms.L2Operator

def RetainedPeriodicitySpec : Prop :=
  ∀ (d : UltravioletData) (a cK : ℝ), UltravioletHypotheses d a cK →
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
            retainedFlowNoiseAmplitude W x t|) atTop (𝓝 (0 : ℝ))

theorem retained_periodicity_checked : RetainedPeriodicitySpec :=
  @Inflation.Cosmology.retained_environment_periodicity

def InverseSquareSpec : Prop :=
  ∀ (r m : ℝ), r ≠ 0 → ∀ (W : ℝ → Mat4), Modulation.NormalizedPhysicalFlow r m W →
    ∃ K b : ℝ, 0 ≤ K ∧ 0 < b ∧ ∀ t ≥ b,
      (0 ≤ retainedEnvironmentEigenvalue W t - 1 / 2 ∧
        retainedEnvironmentEigenvalue W t - 1 / 2 ≤ K ^ 2 / t ^ 2) ∧
      retainedEnvironmentPeriodError W r t ≤ K ^ 2 / t ^ 2

theorem inverse_square_checked : InverseSquareSpec :=
  @Inflation.Cosmology.retained_environment_inverse_square

def PhysicalPeriodRateSpec : Prop :=
  ∀ (r m : ℝ), r ≠ 0 → ∀ (W : ℝ → Mat4), Modulation.NormalizedPhysicalFlow r m W →
    ∀ (x : ℝ), 0 < x → ∃ C b : ℝ, 0 ≤ C ∧ 0 < b ∧ x ≤ b ∧ ∀ t ≥ b,
      |flowResponse W x (periodShift r t) - flowResponse W x t| +
        |retainedFlowNoiseAmplitude W x (periodShift r t) -
          retainedFlowNoiseAmplitude W x t| ≤ C / t

theorem physical_period_rate_checked : PhysicalPeriodRateSpec :=
  @Inflation.Cosmology.retained_environment_period_rate

def UniformFamilySpec : Prop :=
  ∀ (P : Type) (K : Set P) (I : Set ℝ) (d : P → UVKernelData)
    (W F : P → ℝ → Mat4) (VE : P → Mat2), UniformUVHypotheses K I d W F VE →
    ∃ C b : ℝ, 0 ≤ C ∧ 0 < b ∧ ∀ p ∈ K, ∀ x ∈ I, ∀ t ≥ b,
      |flowResponse (W p) x (periodShift (d p).rInf t) - flowResponse (W p) x t| +
        |Matrix.det (flowNoise (W p) (VE p) x (periodShift (d p).rInf t)) -
          Matrix.det (flowNoise (W p) (VE p) x t)| ≤ C * (d p).epsUV t

theorem uniform_family_checked : UniformFamilySpec :=
  @Inflation.Cosmology.uniform_environment_periodicity

def RetainedOperatorSpec : Prop :=
  ∀ (W : ℝ → Mat4) (hW : ∀ u > 0, IsPaperSymplectic (W u))
    (x t : {u : ℝ // 0 < u}),
    Bosonic.ActualGaussianWeylLaw (Bosonic.flowRetainedChannel W hW x t)
      (systemBlock (fundamentalFlow W x.val t.val)) (retainedFlowNoise W x.val t.val)

theorem retained_operator_checked : RetainedOperatorSpec :=
  @Inflation.Bosonic.flow_retained_channel_weyl_law

def VaryingNoiseSpec : Prop :=
  ∀ nuS nuT a b : ℝ, 0 ≤ nuS →
    abs (nuS * abs (1 - b) - nuT * abs (1 - a)) ≤
      nuS * abs (b - a) + abs (1 - a) * abs (nuS - nuT)

theorem varying_noise_checked : VaryingNoiseSpec :=
  @Inflation.varying_environment_noise_difference

theorem retained_covariance_is_same_reference_block (W : ℝ → Mat4) (t : ℝ) :
    retainedEnvironmentCovariance W t = block22 (symplecticVacuumCovariance (W t)) := rfl

theorem retained_noise_uses_preparation_time (W : ℝ → Mat4) (x t : ℝ) :
    retainedFlowNoise W x t = msChannelNoise (environmentBlock (fundamentalFlow W x t))
      (block22 (symplecticVacuumCovariance (W t))) := rfl

theorem fixed_response_environment_change :
    abs ((1 : ℝ) * abs (1 - 0) - (1 / 2) * abs (1 - 0)) = 1 / 2 ∧
      abs ((0 : ℝ) - 0) = 0 := by norm_num

theorem rank_boundary_zero_noise (nuS nuT : ℝ) :
    abs (nuS * abs ((1 : ℝ) - 1) - nuT * abs ((1 : ℝ) - 1)) = 0 := by norm_num

theorem fixed_environment_reduction (nu a b : ℝ) (hnu : 0 ≤ nu) :
    abs (nu * abs (1 - b) - nu * abs (1 - a)) ≤ nu * abs (b - a) := by
  simpa using varying_environment_noise_difference (nuT := nu) (a := a) (b := b) hnu

theorem negative_coupling_massless_inverse_square (W : ℝ → Mat4)
    (hW : Modulation.NormalizedPhysicalFlow (-1) 0 W) :
    ∃ K b : ℝ, 0 ≤ K ∧ 0 < b ∧ ∀ t ≥ b,
      (0 ≤ retainedEnvironmentEigenvalue W t - 1 / 2 ∧
        retainedEnvironmentEigenvalue W t - 1 / 2 ≤ K ^ 2 / t ^ 2) ∧
      retainedEnvironmentPeriodError W (-1) t ≤ K ^ 2 / t ^ 2 :=
  Inflation.Cosmology.retained_environment_inverse_square (-1) 0 (by norm_num) W hW

theorem negative_coupling_massless_period (W : ℝ → Mat4)
    (hW : Modulation.NormalizedPhysicalFlow (-1) 0 W) (x : ℝ) (hx : 0 < x) :
    ∃ C b : ℝ, 0 ≤ C ∧ 0 < b ∧ x ≤ b ∧ ∀ t ≥ b,
      |flowResponse W x (periodShift (-1) t) - flowResponse W x t| +
        |retainedFlowNoiseAmplitude W x (periodShift (-1) t) -
          retainedFlowNoiseAmplitude W x t| ≤ C / t :=
  Inflation.Cosmology.retained_environment_period_rate (-1) 0 (by norm_num) W hW x hx

end InflationRetainedEnvironmentTests

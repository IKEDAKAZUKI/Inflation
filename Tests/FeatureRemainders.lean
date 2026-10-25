import Inflation

/-! Independent complete error specifications for the physical feature signal,
including its positive normalization and polynomial kick dependence. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace InflationFeatureRemainderTests
open Inflation Inflation.Features Inflation.Modulation Filter Topology
open scoped Matrix.Norms.L2Operator

def Equation66Spec : Prop :=
  ∀ (r m : ℝ) (_hr : r ≠ 0) (W : ℝ → Mat4) (_hW : NormalizedPhysicalFlow r m W)
    (G : ℝ) (_hG : 0≤G),
    ∃ C t0 : ℝ,0≤C ∧ 0<t0 ∧ ∀ ell t g : ℝ,0<ell → t0≤t → |g|≤G →
      0<((fundamentalFlow W ell t)*symplecticVacuumCovariance (W t)*
        (fundamentalFlow W ell t).transpose) q q ∧
      |covarianceChange (fundamentalFlow W ell t) (symplecticVacuumCovariance (W t)) g q q /
          ((fundamentalFlow W ell t)*symplecticVacuumCovariance (W t)*
            (fundamentalFlow W ell t).transpose) q q-
        featureEnvelopeFraction (observeRow (fundamentalFlow W ell t))*
          (-g*Real.sin (2*featureFastPhase (observeRow (fundamentalFlow W ell t)))+
            g^2*(Real.sin (featureFastPhase (observeRow (fundamentalFlow W ell t))))^2)|≤C*|g|/t

theorem equation66_checked : Equation66Spec := @Inflation.Cosmology.equation66_error

def PolynomialKickErrorSpec : Prop :=
  ∀ (r m : ℝ) (_hr : r ≠ 0) (W : ℝ → Mat4) (_hW : NormalizedPhysicalFlow r m W),
    ∃ C t0 : ℝ,0≤C ∧ 0<t0 ∧ ∀ ell t g : ℝ,0<ell → t0≤t →
      0<((fundamentalFlow W ell t)*symplecticVacuumCovariance (W t)*
        (fundamentalFlow W ell t).transpose) q q ∧
      |physicalFeatureSignal W ell t g-physicalFeatureLeading W ell t g|≤C*(|g|+g^2)/t

theorem polynomial_kick_error_checked : PolynomialKickErrorSpec :=
  @Inflation.Modulation.physical_feature_polynomial_remainder

def HarmonicEnvelopeSpec : Prop :=
  ∀ (r m : ℝ) (_hr : r ≠ 0) (W : ℝ → Mat4) (_hW : NormalizedPhysicalFlow r m W)
    (ell : ℝ) (_hell : 0<ell),
    ∃ psi C t0 : ℝ,0≤C ∧ 0<t0 ∧ ∀ t≥t0,
      |featureEnvelopeFraction (observeRow (fundamentalFlow W ell t))-
        (1/2+(rowInvariant (observeRow (W ell))/2)*Real.cos (r*Real.log t+psi))|≤C/t

theorem harmonic_envelope_checked : HarmonicEnvelopeSpec := @Inflation.Cosmology.harmonic_envelope_error

def UniformEnvelopeSpec : Prop :=
  ∀ (r m : ℝ) (_hr : r ≠ 0) (W : ℝ → Mat4) (_hW : NormalizedPhysicalFlow r m W),
    ∃ C t0 : ℝ,0≤C ∧ 0<t0 ∧ ∀ ell t : ℝ,0<ell → t0≤t →
      |featureEnvelopeFraction (observeRow (fundamentalFlow W ell t))-
        envelope (curvatureRow (W ell)) (entropyRow (W ell)) (r*Real.log t/2)|≤C/t

theorem uniform_envelope_checked : UniformEnvelopeSpec := @Inflation.Modulation.physical_envelope_preparation_rate

theorem zero_kick_exact (W : ℝ → Mat4) (ell t : ℝ) :
    physicalFeatureSignal W ell t 0=0 ∧ physicalFeatureLeading W ell t 0=0 := by
  simp [physicalFeatureSignal,physicalFeatureLeading,covarianceChange,kick]

end InflationFeatureRemainderTests

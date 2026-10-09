import Mukanov.Analysis.ConditionalPrimitive
import Mukanov.MS.InteractionKernel
import Mukanov.Persistent.PhaseSeparation
import Mukanov.Symplectic.NormalizedLimit
import Mukanov.QSI.StationaryDynamics

namespace Mukanov.PaperSpecV12
open Filter Topology Set MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder

/-- The full concrete MS coefficient identity, without a sign restriction on r. -/
def ConcreteInteraction : Prop :=
  ∀ r m2 xStar x : ℝ, x ≠ 0 →
    msInteractionGenerator r m2 xStar x = (r/(2*x)) • BS4.kBS4 +
      (1/x) • msOscillatoryKernel r (x-xStar) + msInteractionRemainder m2 xStar x

theorem concreteInteraction_checked : ConcreteInteraction := by
  intro r m2 xStar x hx
  exact ms_interaction_generator_exact hx r m2 xStar

/-- Independent inequality for the actual phase family, including singular blocks. -/
def PhaseGap : Prop :=
  ∀ (theta : ℝ) (F : Mat4), IsPaperSymplectic F →
    1 - 2*‖F-1‖^2 ≤ Matrix.det (systemBlock (phaseOrbit theta F 0)) -
      Matrix.det (systemBlock (phaseOrbit theta F (Real.pi/2)))

theorem phaseGap_checked : PhaseGap := by
  intro theta F hF
  exact phaseOrbit_determinant_gap theta hF

/-- A conditional improper limit is constructed from finite-interval derivatives. -/
def ConditionalTail : Prop :=
  ∀ (K Q E : ℝ → Mat4) (X : ℝ), 0 < X →
    ContinuousOn K (Ioi 0) → ContinuousOn E (Ioi 0) →
    (∀ u > 0, HasDerivAt Q (K u + E u) u) →
    Tendsto Q atTop (𝓝 0) → IntegrableOn E (Ioi X) →
    HasImproperIntegralAtTop K X (-Q X - ∫ u in Ioi X, E u)

theorem conditionalTail_checked : ConditionalTail := by
  intro K Q E X hX hcK hcE hd ht hi
  exact conditional_tail_from_primitive hX hcK hcE hd ht hi

/-- The actual noise, not a separately defined stationary evolution. -/
def StationaryNoise : Prop :=
  ∀ (mu a b c N : ℝ), mu ≠ 0 →
    qsiNoise mu N (qsiDiffusionMatrix a b c) = qsiStationaryCovariance mu a b c -
      qsiXMatrix mu N * qsiStationaryCovariance mu a b c * (qsiXMatrix mu N).transpose

theorem stationaryNoise_checked : StationaryNoise := by
  intro mu a b c N hmu
  exact qsiNoise_stationary_formula hmu a b c N

/-- This checks an algebraic stationary margin, not dynamical attraction. -/
def StationaryDeterminantMargin : Prop :=
  ∀ (mu a b c : ℝ), 0 < mu → mu < 3/2 →
    (qsiInfinitesimalCP (qsiDiffusionMatrix a b c)).PosSemidef →
    (1/4 : ℝ) < Matrix.det (qsiStationaryCovariance mu a b c)

theorem stationaryDeterminantMargin_checked : StationaryDeterminantMargin := by
  intro mu a b c hmu hlight hCP
  exact qsi_stationary_det_strict hmu hlight hCP

/-- Inverse normalization follows from the same real symplectic solution. -/
def InverseNormalization : Prop :=
  ∀ (F : ℝ → Mat4) (a : ℝ),
    (∀ x > a, IsPaperSymplectic (F x)) → Tendsto F atTop (𝓝 1) →
    Tendsto (fun x => (F x)⁻¹) atTop (𝓝 1)

theorem inverseNormalization_checked : InverseNormalization := by
  intro F a hs ht
  exact normalized_symplectic_inverse_tendsto hs ht

end Mukanov.PaperSpecV12

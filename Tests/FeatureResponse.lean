import Inflation
import Tests.TheoremStatements

/-! Independent complete specifications for the exact correlated feature identities. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace InflationFeatureTests
open Inflation Inflation.Features MeasureTheory

/-- The full correlated covariance before and after the curvature kick. -/
def CovarianceChangeSpec : Prop :=
  ∀ (S V : Mat4) (g : ℝ),
    (S*kick g)*V*(S*kick g).transpose-S*V*S.transpose=
      S*(kick g*V*(kick g).transpose-V)*S.transpose

theorem covariance_change_checked : CovarianceChangeSpec := @equation61

def ExactVarianceSpec : Prop :=
  ∀ (S V : Mat4),V.transpose=V → ∀ g : ℝ,
    (S*(kick g*V*(kick g).transpose-V)*S.transpose) (0,0) (0,0)=
      -2*g*S (0,0) (0,1)*(S*V) (0,0) (0,0)+
      g^2*(S (0,0) (0,1))^2*V (0,0) (0,0)

theorem exact_variance_checked : ExactVarianceSpec := @equation62

def HarmonicRowSpec : Prop :=
  ∀ (u v : Row) (theta : ℝ),
    rowSq (mixedS u v theta)=(rowSq u+rowSq v)/2+
      (rowSq u-rowSq v)/2*Real.cos (2*theta)+rowDot u v*Real.sin (2*theta)

theorem harmonic_row_checked : HarmonicRowSpec := @equation68

def ConservedDenominatorSpec : Prop :=
  ∀ (u v : Row) (theta : ℝ),
    rowSq (mixedS u v theta)+rowSq (mixedE u v theta)=rowSq u+rowSq v

theorem denominator_checked : ConservedDenominatorSpec := @mixed_total

def ExactAmplitudeSpec : Prop :=
  ∀ (u v : Row) (theta : ℝ),
    let alpha := mixedS u v theta
    let beta := mixedE u v theta
    Real.sqrt ((rowSq alpha-rowSq beta)^2/4+(rowDot alpha beta)^2)/(rowSq alpha+rowSq beta)=
      Real.sqrt ((rowSq u-rowSq v)^2/4+(rowDot u v)^2)/(rowSq u+rowSq v)

theorem exact_amplitude_checked : ExactAmplitudeSpec := @equation70

def AmplitudeBoundsSpec : Prop :=
  ∀ (u v : Row),0<rowSq u+rowSq v →
    0≤envelopeAmplitude u v ∧ envelopeAmplitude u v≤1/2

theorem amplitude_bounds_checked : AmplitudeBoundsSpec := @amplitude_bounds

def AmplitudeExtremaSpec : Prop :=
  ∀ (u v : Row),0<rowTotal u v →
    (∀ theta,|envelope u v theta-1/2|≤envelopeAmplitude u v) ∧
    (∃ theta,envelope u v theta=1/2+envelopeAmplitude u v) ∧
    (∃ theta,envelope u v theta=1/2-envelopeAmplitude u v)

theorem amplitude_extrema_checked : AmplitudeExtremaSpec := @envelope_extrema

def MeanSpec : Prop :=
  ∀ (u v : Row),0<rowTotal u v →
    (∫ theta in (0 : ℝ)..Real.pi,envelope u v theta)/Real.pi=1/2

theorem mean_checked : MeanSpec := @envelope_period_mean

def LogarithmicHarmonicSpec : Prop :=
  ∀ (u v : Row),0<rowTotal u v → ∀ r : ℝ,
    ∃ psi : ℝ,∀ x : ℝ,envelope u v (r*Real.log x/2)=
      1/2+envelopeAmplitude u v*Real.cos (r*Real.log x+psi)

theorem logarithmic_harmonic_checked : LogarithmicHarmonicSpec := @logarithmic_harmonic_form

def LogarithmicPeriodSpec : Prop :=
  ∀ (u v : Row) (r : ℝ),r ≠ 0 → ∀ x : ℝ,0<x →
    envelope u v (r*Real.log (x*Real.exp (2*Real.pi/|r|))/2)=envelope u v (r*Real.log x/2)

theorem logarithmic_period_checked : LogarithmicPeriodSpec := @logarithmic_periodicity

def PhysicalDenominatorSpec : Prop :=
  ∀ W : Mat4,IsPaperSymplectic W → 0<rowTotal (curvatureRow W) (entropyRow W)

theorem physical_denominator_checked : PhysicalDenominatorSpec := @physical_row_total_pos

def CorrelatedBDSpec : Prop :=
  ∀ (W : ℝ → Mat4),(∀ x>0,IsPaperSymplectic (W x)) → ∀ (x t : ℝ),0<t → ∀ g : ℝ,
    let S := fundamentalFlow W x t
    let V := symplecticVacuumCovariance (W t)
    ((S*kick g)*V*(S*kick g).transpose-symplecticVacuumCovariance (W x)) q q=
      -2*g*responseA S*responseB S V+g^2*(responseA S)^2*featureVariance V

theorem correlated_bd_checked : CorrelatedBDSpec := by
  intro W hW x t ht g
  exact bd_variance_change hW x ht g

/-- The public entry points satisfy independently specified proposition and
ultraviolet theorem types. -/
theorem current_proposition_checked : InflationTests.Proposition1Spec := @Inflation.Cosmology.proposition1
theorem current_theorem_checked : InflationTests.UltravioletTheoremSpec := @Inflation.Cosmology.theorem1

theorem balanced_amplitude_zero : envelopeAmplitude ![1,0] ![0,1]=0 := by
  norm_num [envelopeAmplitude,amplitudeRadicand,rowTotal,rowSq,rowDot]

theorem maximal_amplitude : envelopeAmplitude ![1,0] ![0,0]=1/2 := pure_beam_splitter_amplitude

theorem zero_kick (S V : Mat4) : covarianceChange S V 0=0 := by
  simp [covarianceChange,kick]

/-- An explicit off-diagonal entry contributes to b_feat. -/
theorem correlated_b (c : ℝ) :
    responseB (fun i j => if i=q ∧ (j=q ∨ j=(1,0)) then 1 else 0)
      (fun i j => if i=j then 1 else if (i=(1,0) ∧ j=q) ∨ (i=q ∧ j=(1,0)) then c else 0)=1+c := by
  rw [cross_covariance_contribution]
  norm_num [q]

end InflationFeatureTests

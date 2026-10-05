import Mukanov.Bosonic.CoherentEffects
import Mukanov.Bosonic.CoherentFourier
import Mukanov.Bosonic.ThermalPreparation
import Mukanov.Bosonic.QSIPreparedDynamics
import Mukanov.Bosonic.BochnerSeries
import Mukanov.Bosonic.HankelEnergyDiagnostic

/-! Independent contracts for the closed portions of external review v29.
The general measure-and-prepare output map and Gaussian EB sufficiency remain
separate obligations. The earlier fourteen v37 statements are retained. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder ENNReal
namespace Mukanov.PaperSpecV38
open Mukanov.Bosonic Mukanov.Bosonic.FockTraceClass MeasureTheory InnerProductSpace

def OriginalCoherentParseval : Prop :=
  ∀ x : FockSpace ℕ, ‖coherentAnalysis x‖ = ‖x‖

theorem originalCoherentParseval_checked : OriginalCoherentParseval := coherent_analysis_norm

def OriginalCoherentNormalization : Prop :=
  coherentAnalysis.adjoint.comp coherentAnalysis = ContinuousLinearMap.id ℂ (FockSpace ℕ) ∧
    coherentEffect Set.univ MeasurableSet.univ = 1

theorem originalCoherentNormalization_checked : OriginalCoherentNormalization :=
  ⟨coherent_analysis_adjoint_identity,coherent_effect_univ⟩

def OriginalCoherentEffects : Prop :=
  ∀ (B : Set (ℝ × ℝ)) (hB : MeasurableSet B),
    0 ≤ coherentEffect B hB ∧ coherentEffect B hB ≤ 1

theorem originalCoherentEffects_checked : OriginalCoherentEffects :=
  fun B hB => ⟨coherent_effect_positive B hB,coherent_effect_le_one B hB⟩

def OriginalCoherentCountableAdditivity : Prop :=
  ∀ (B : ℕ → Set (ℝ × ℝ)) (hB : ∀ n, MeasurableSet (B n)),
    Pairwise (fun i j => Disjoint (B i) (B j)) →
    ∀ x y : FockSpace ℕ,
      HasSum (fun n => inner ℂ x (coherentEffect (B n) (hB n) y))
        (inner ℂ x (coherentEffect (⋃ n, B n) (MeasurableSet.iUnion hB) y))

theorem originalCoherentCountableAdditivity_checked : OriginalCoherentCountableAdditivity :=
  coherent_effect_countably_additive

def OriginalCoherentFourier : Prop :=
  ∀ xi : WeylSpace,
    coherentWeakIntegral (coherentPhase (weylAmplitude xi))
      (coherent_phase_continuous (weylAmplitude xi)).aestronglyMeasurable
      1 (fun p => (coherent_phase_norm (weylAmplitude xi) p).le) =
      Complex.exp ((-‖xi‖^2/4 : ℝ):ℂ) • weyl xi

theorem originalCoherentFourier_checked : OriginalCoherentFourier := coherent_weyl_fourier

def OriginalThermalPreparation : Prop :=
  ∀ (nu : ℝ) (hnu : 1/2 ≤ nu),
    HasFiniteOneModeEnergy (thermalPreparation nu hnu).operator ∧
    ∀ xi : WeylSpace, fockTrace ((thermalPreparation nu hnu).operator * weyl xi) =
      Complex.exp ((-nu*‖xi‖^2/2 : ℝ):ℂ)

theorem originalThermalPreparation_checked : OriginalThermalPreparation :=
  fun nu hnu => ⟨thermal_preparation_finite_energy nu hnu,thermal_preparation_weyl nu hnu⟩

def OriginalThermalEndpoint : Prop :=
  ofDensity (thermalPreparation (1/2) (le_refl _)) = numberVacuum

theorem originalThermalEndpoint_checked : OriginalThermalEndpoint := thermal_preparation_half

def OriginalPreparedQSIReferenceEvolution : Prop :=
  ∀ (mu N h : ℝ) (D : Mat2) (hD : D.IsSymm) (hm : 0 < mu)
    (hN : 0 ≤ N) (hh : 0 ≤ h) (hCP : (qsiInfinitesimalCP D).PosSemidef)
    (kappa : Type) (T : FockTraceClass (ℕ × kappa)),
    (qsiEnergyInputChannel mu (N+h) D hD hm (add_nonneg hN hh) hCP).tensor kappa T =
      (qsiImplementedChannel mu h D hD hh hCP).tensor kappa
        ((qsiEnergyInputChannel mu N D hD hm hN hCP).tensor kappa T)

theorem originalPreparedQSIReferenceEvolution_checked : OriginalPreparedQSIReferenceEvolution :=
  qsi_energy_input_reference_cocycle

def OriginalPreparedQSIEBEquivalence : Prop :=
  ∀ (mu N : ℝ) (D : Mat2) (hD : D.IsSymm) (hm : 0 < mu)
    (hN : 0 ≤ N) (hCP : (qsiInfinitesimalCP D).PosSemidef),
    (qsiEnergyInputChannel mu N D hD hm hN hCP).IsEntanglementBreaking ↔
      (qsiImplementedChannel mu N D hD hN hCP).IsEntanglementBreaking

theorem originalPreparedQSIEBEquivalence_checked : OriginalPreparedQSIEBEquivalence :=
  qsi_energy_input_eb_iff

/-- Literal energy-aligned source contract retains the original raw output,
input excitation, energy ratio, stochastic window and tolerance. -/
def OriginalEnergyAlignedHankel : Prop :=
  let a := qsiShellQQ qsiBenchmarkPhi
  let b := qsiShellQP qsiBenchmarkPhi qsiBenchmarkMomentum
  let c := qsiShellPP qsiBenchmarkMomentum
  let V := qsiStationaryFieldVariance (1/5) a b c
  qsiTrueDiscrepancy (1/5) 1 a b c V (1/10) 15 ≤ (1/1000:ℝ) ∧
    qsiSourceAccuracyTime (1/5) 1 a b c V 15 (1/1000) ≤ ENNReal.ofReal (1/10:ℝ) ∧
    (∃ he : HasFiniteFockEnergy (qsiEnergyPreparedInput (1/5) (by norm_num) 1 (by norm_num)).operator,
      qsiPatchInputEnergy (1/5) (qsiEnergyPreparedInput (1/5) (by norm_num) 1 (by norm_num)) he -
        (1/10:ℝ) = (1/5:ℝ)) ∧
    0 < Real.log ‖(qsiHankelEnergyInput (1/10) (by norm_num)).sourceTMSVOutputPT 1 (by norm_num)‖ ∧
    ¬ (qsiHankelImplemented (1/10) (by norm_num)).IsEntanglementBreaking

theorem originalEnergyAlignedHankel_checked : OriginalEnergyAlignedHankel :=
  qsi_hankel_energy_aligned_nonimplication

end Mukanov.PaperSpecV38

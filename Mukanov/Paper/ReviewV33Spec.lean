import Mukanov.Bosonic.SqueezingChannel
import Mukanov.Bosonic.FockEnergy
import Mukanov.Bosonic.MixedCovariance

/-! Independent source-facing obligations for the constructive v33 step.
The existence statements construct a specific active Gaussian family. General
MS/QSI implementing unitaries, the original retained reference evolution, and
finite-energy/covariance conclusions for their source outputs remain open. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Mukanov.PaperSpecV33
open Mukanov.Bosonic InnerProductSpace MeasureTheory
open Mukanov.Bosonic.FockTraceClass

/-- All normalized source parameters, including the product-vacuum endpoint. -/
def OriginalTMSVCoherentIntegral : Prop :=
  ∀ (lam : ℝ), 0 ≤ lam → lam < 1 →
    Integrable (fun p : ℝ × ℝ => planeGaussian 1 0 0 0 p •
      fockProduct (exponentialVector (planeAmplitude p))
        (exponentialVector ((lam : ℂ) * star (planeAmplitude p)))) ∧
    (∀ p : ℝ × ℝ,
      ‖planeGaussian 1 0 0 0 p • fockProduct (exponentialVector (planeAmplitude p))
        (exponentialVector ((lam : ℂ) * star (planeAmplitude p)))‖ =
        ‖planeGaussian ((1 - lam ^ 2) / 2) 0 0 0 p‖) ∧
    (Real.sqrt (1 - lam ^ 2) / Real.pi : ℂ) •
      (∫ p : ℝ × ℝ, planeGaussian 1 0 0 0 p •
        fockProduct (exponentialVector (planeAmplitude p))
          (exponentialVector ((lam : ℂ) * star (planeAmplitude p)))) =
      schmidtVector (tmsvCoefficient lam)

theorem originalTMSVCoherentIntegral_checked : OriginalTMSVCoherentIntegral := by
  intro lam h0 h1
  exact ⟨tmsv_coherent_integrand_integrable lam h0 h1,
    tmsv_coherent_integrand_norm lam, tmsv_coherent_integral lam h0 h1⟩

/-- The source density and trace order are the manuscript's original ones. -/
def OriginalTMSVClosedCharacteristic : Prop :=
  ∀ (n : ℝ) (hn : 0 < n) (xi zeta : WeylSpace),
    let lam : ℂ := tmsvParameter n
    let a := weylAmplitude xi
    let b := weylAmplitude zeta
    fockTrace ((sourceTMSV n hn).operator *
      fockTensorOperator (weyl xi) (weyl zeta)) =
      Complex.exp (-(1 + lam ^ 2) * (star a * a + star b * b) / (2 * (1 - lam ^ 2)) +
        lam * (a * b + star a * star b) / (1 - lam ^ 2))

theorem originalTMSVClosedCharacteristic_checked : OriginalTMSVClosedCharacteristic := by
  intro n hn xi zeta
  exact source_tmsv_joint_characteristic n hn xi zeta

/-- Existence and the observable action of an actual Hilbert unitary are conclusions. -/
def OriginalTwoModeSqueezingImplementer : Prop :=
  ∀ (lam : ℝ), 0 ≤ lam → lam < 1 →
    ∃ U : FockSpace (ℕ × ℕ) ≃ₗᵢ[ℂ] FockSpace (ℕ × ℕ),
      U (ket (0, 0)) = schmidtVector (tmsvCoefficient lam) ∧
      ∀ a b : ℂ,
        U.toLinearIsometry.toContinuousLinearMap.adjoint.comp
          ((fockTensorOperator (displacement a) (displacement b)).comp U.toLinearIsometry.toContinuousLinearMap) =
        fockTensorOperator
          (displacement ((Real.sqrt (1 - lam ^ 2) : ℂ)⁻¹ * (a - (lam : ℂ) * star b)))
          (displacement ((Real.sqrt (1 - lam ^ 2) : ℂ)⁻¹ * (b - (lam : ℂ) * star a)))

theorem originalTwoModeSqueezingImplementer_checked : OriginalTwoModeSqueezingImplementer := by
  intro lam h0 h1
  refine ⟨twoModeSqueezing lam h0 h1, two_mode_squeezing_vacuum lam h0 h1, ?_⟩
  intro a b
  simpa only [jointDisplacement, squeezingAmplitude, squeezingScale, Prod.fst, Prod.snd,
    Complex.ofReal_inv, Complex.ofReal_neg, neg_mul, sub_eq_add_neg] using
      two_mode_squeezing_adjoint_displacement lam h0 h1 (a, b)

/-- The complete complex trace class is the input domain of the constructed map. -/
def OriginalSqueezingAllInputAction : Prop :=
  ∀ (lam : ℝ), 0 ≤ lam → lam < 1 →
    ∃ U : FockSpace (ℕ × ℕ) ≃ₗᵢ[ℂ] FockSpace (ℕ × ℕ),
      U (ket (0, 0)) = schmidtVector (tmsvCoefficient lam) ∧
      ∀ (T : FockTraceClass (ℕ × ℕ)) (a b : ℂ),
        boundedPairing (fockTensorOperator (displacement a) (displacement b))
          (isometryPush U.toLinearIsometry T) =
        boundedPairing (fockTensorOperator
          (displacement ((Real.sqrt (1 - lam ^ 2) : ℂ)⁻¹ * (a - (lam : ℂ) * star b)))
          (displacement ((Real.sqrt (1 - lam ^ 2) : ℂ)⁻¹ * (b - (lam : ℂ) * star a)))) T

theorem originalSqueezingAllInputAction_checked : OriginalSqueezingAllInputAction := by
  intro lam h0 h1
  refine ⟨twoModeSqueezing lam h0 h1, two_mode_squeezing_vacuum lam h0 h1, ?_⟩
  intro T a b
  simpa only [jointDisplacement, squeezingAmplitude, squeezingScale, Prod.fst, Prod.snd,
    Complex.ofReal_inv, Complex.ofReal_neg, neg_mul, sub_eq_add_neg] using
      two_mode_squeezing_trace_law lam h0 h1 T a b

/-- Source preparation has actual energy and covariance conclusions. This is the
joint input-state preparation, not a general reduced-channel output theorem. -/
def OriginalSourcePreparationEnergy : Prop :=
  ∀ (n : ℝ) (hn : 0 < n),
    ∃ U : FockSpace (ℕ × ℕ) ≃ₗᵢ[ℂ] FockSpace (ℕ × ℕ),
      let rho := isometryPush U.toLinearIsometry (rankOneOp (ket (0, 0)) (ket (0, 0)))
      rho = ofDensity (sourceTMSV n hn) ∧ HasFiniteFockEnergy rho.val ∧
        HasFockCovariance rho.val 0 (tmsvActualCovariance n)

theorem originalSourcePreparationEnergy_checked : OriginalSourcePreparationEnergy := by
  intro n hn
  refine ⟨twoModeSqueezing (tmsvParameter n) (tmsv_parameter_range hn).1.le
    (tmsv_parameter_range hn).2, ?_⟩
  dsimp only
  rw [two_mode_squeezing_prepares_source n hn]
  exact ⟨rfl, (source_tmsv_energy_sum n hn).summable, source_tmsv_mixed_covariance hn⟩

/-- Existence of an actual all-reference Gaussian amplifier, built from a unitary
and actual vacuum insertion. The general MS reference is unchanged. -/
def OriginalVacuumAmplifierConstruction : Prop :=
  ∀ (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam < 1),
    ∃ (U : FockSpace (ℕ × ℕ) ≃ₗᵢ[ℂ] FockSpace (ℕ × ℕ)) (C : FockChannel ℕ ℕ),
      U (ket (0, 0)) = schmidtVector (tmsvCoefficient lam) ∧
      (∀ T, C.map T = partialTrace (isometryPush U.toLinearIsometry
        (densityInsertion (rankOneOp (ket 0) (ket 0)) T))) ∧
      ∀ (T : FockTraceClass ℕ) (xi : WeylSpace),
        fockTrace ((C.map T).val * weyl xi) =
          Complex.exp (((-((Real.sqrt (1 - lam ^ 2))⁻¹ * lam) ^ 2 * ‖xi‖ ^ 2 / 4 : ℝ) : ℂ)) *
            fockTrace (T.val * weyl ((Real.sqrt (1 - lam ^ 2))⁻¹ • xi))

theorem originalVacuumAmplifierConstruction_checked : OriginalVacuumAmplifierConstruction := by
  intro lam h0 h1
  exact ⟨twoModeSqueezing lam h0 h1, vacuumAmplifier lam h0 h1,
    two_mode_squeezing_vacuum lam h0 h1, fun _ => rfl,
    vacuum_amplifier_weyl_law lam h0 h1⟩

/-- The same actual amplifier acts on the same original source TMSV. -/
def OriginalAmplifierSourceJointLaw : Prop :=
  ∀ (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam < 1) (n : ℝ) (hn : 0 < n) (xi zeta : WeylSpace),
    fockTrace (((vacuumAmplifier lam h0 h1).sourceTMSVOutput n hn).val *
      fockTensorOperator (weyl xi) (weyl zeta)) =
      Complex.exp (((-((Real.sqrt (1 - lam ^ 2))⁻¹ * lam) ^ 2 * ‖xi‖ ^ 2 / 4 : ℝ) : ℂ)) *
        Complex.exp (tmsvDisplacementExponent (tmsvParameter n)
          (weylAmplitude ((Real.sqrt (1 - lam ^ 2))⁻¹ • xi)) (weylAmplitude zeta))

theorem originalAmplifierSourceJointLaw_checked : OriginalAmplifierSourceJointLaw := by
  exact vacuum_amplifier_source_tmsv_characteristic

end Mukanov.PaperSpecV33

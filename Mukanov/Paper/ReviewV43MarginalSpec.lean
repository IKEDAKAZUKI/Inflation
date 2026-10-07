import Mukanov.Bosonic.ActualMarginalPurity

/-! Literal original one-mode density and reference-marginal specifications.
Each proposition keeps the actual density operator in its squared trace. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mukanov.PaperMarginalSpecV43
open Mukanov.Bosonic Mukanov.Bosonic.FockTraceClass

def OriginalOneModePurity : Prop :=
  ∀ (rho : FockDensity ℕ) (V : Mat2) (hV : V.PosDef)
    (hW : ∀ xi : WeylSpace, fockTrace (rho.operator*weyl xi)=
      Complex.exp ((-oneCovarianceForm V xi/2 : ℝ):ℂ)),
    IsFockTraceClass (rho.operator*rho.operator) ∧
      fockTrace (rho.operator*rho.operator)=((1/(2*Real.sqrt (Matrix.det V)):ℝ):ℂ)

theorem originalOneModePurity_checked : OriginalOneModePurity :=
  @Mukanov.Bosonic.actual_one_mode_gaussian_purity

def OriginalReferenceCurvaturePurity : Prop :=
  ∀ (rho : FockDensity (ℕ × ℕ)) (V : JointPhaseMatrix)
    (hV : V.PosDef)
    (hW : ∀ a : JointQuadratureDirection, densityWeylCharacteristic rho a=
      Complex.exp ((-jointQuadraticForm V a/2 : ℝ):ℂ)),
    IsFockTraceClass ((partialTraceDensity rho).operator*(partialTraceDensity rho).operator) ∧
      fockTrace ((partialTraceDensity rho).operator*(partialTraceDensity rho).operator)=
        ((1/(2*Real.sqrt (Matrix.det (block11 V))):ℝ):ℂ)

theorem originalReferenceCurvaturePurity_checked : OriginalReferenceCurvaturePurity :=
  @Mukanov.Bosonic.actual_reference_curvature_purity

def OriginalReferenceEntropyPurity : Prop :=
  ∀ (rho : FockDensity (ℕ × ℕ)) (V : JointPhaseMatrix)
    (hV : V.PosDef)
    (hW : ∀ a : JointQuadratureDirection, densityWeylCharacteristic rho a=
      Complex.exp ((-jointQuadraticForm V a/2 : ℝ):ℂ)),
    IsFockTraceClass ((retainedEnvironmentDensity rho).operator*(retainedEnvironmentDensity rho).operator) ∧
      fockTrace ((retainedEnvironmentDensity rho).operator*(retainedEnvironmentDensity rho).operator)=
        ((1/(2*Real.sqrt (Matrix.det (block22 V))):ℝ):ℂ)

theorem originalReferenceEntropyPurity_checked : OriginalReferenceEntropyPurity :=
  @Mukanov.Bosonic.actual_reference_entropy_purity

def OriginalMSReferenceCurvaturePurity : Prop :=
  ∀ {r m2 xStar ell : ℝ}
    (hr : r ≠ 0) (he : 0 < ell) (hs : ell ≤ xStar) (x : MSTailScale r ell),
    let rho := msBDReference (m2 := m2) hr he hs x
    let V := symplecticVacuumCovariance (msCanonicalW (m2 := m2) hr he hs x.val)
    IsFockTraceClass ((partialTraceDensity rho).operator*(partialTraceDensity rho).operator) ∧
      fockTrace ((partialTraceDensity rho).operator*(partialTraceDensity rho).operator)=
        ((1/(2*Real.sqrt (Matrix.det (block11 V))):ℝ):ℂ)

theorem originalMSReferenceCurvaturePurity_checked : OriginalMSReferenceCurvaturePurity :=
  @Mukanov.Bosonic.ms_original_reference_curvature_purity

def OriginalMSReferenceEntropyPurity : Prop :=
  ∀ {r m2 xStar ell : ℝ}
    (hr : r ≠ 0) (he : 0 < ell) (hs : ell ≤ xStar) (x : MSTailScale r ell),
    let sigma := msRetainedEntropyDensity (m2 := m2) hr he hs x
    let V := symplecticVacuumCovariance (msCanonicalW (m2 := m2) hr he hs x.val)
    IsFockTraceClass (sigma.operator*sigma.operator) ∧
      fockTrace (sigma.operator*sigma.operator)=
        ((1/(2*Real.sqrt (Matrix.det (block22 V))):ℝ):ℂ)

theorem originalMSReferenceEntropyPurity_checked : OriginalMSReferenceEntropyPurity :=
  @Mukanov.Bosonic.ms_original_reference_entropy_purity

def OriginalMSFiniteSurfaceCurvaturePurity : Prop :=
  ∀ {r m2 xStar ell : ℝ}
    (hr : r ≠ 0) (he : 0 < ell) (hs : ell ≤ xStar) (x initial : MSTailScale r ell),
    let rho := msFiniteSurfaceReference (m2 := m2) hr he hs x initial
    let V := symplecticVacuumCovariance
      (fundamentalFlow (msCanonicalW (m2 := m2) hr he hs) x.val initial.val)
    IsFockTraceClass ((partialTraceDensity rho).operator*(partialTraceDensity rho).operator) ∧
      fockTrace ((partialTraceDensity rho).operator*(partialTraceDensity rho).operator)=
        ((1/(2*Real.sqrt (Matrix.det (block11 V))):ℝ):ℂ)

theorem originalMSFiniteSurfaceCurvaturePurity_checked : OriginalMSFiniteSurfaceCurvaturePurity :=
  @Mukanov.Bosonic.ms_finite_surface_reference_curvature_purity

end Mukanov.PaperMarginalSpecV43

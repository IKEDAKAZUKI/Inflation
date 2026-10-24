import Inflation.Theorems
import Inflation.Modulation
import Inflation.Features.HarmonicStatistics
import Inflation.Features.ResponseRows
import Inflation.Features.CorrelatedState

/-! Public names aligned to the 28-page generalized manuscript dated October 10, 2026.
The earlier numbered names in Inflation remain available with their original types. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Cosmology
open Inflation Inflation.Bosonic Inflation.Bosonic.FockTraceClass MeasureTheory Set Filter Topology
open scoped Matrix.Norms.L2Operator ComplexOrder ENNReal

theorem proposition1 :
  ∀ (C : FockChannel ℕ ℕ) (data : GaussianChannel1)
    (hC : ActualGaussianWeylLaw C data.X data.Y) (hCP : data.Physical)
    (ht : Matrix.det data.X≤0),
    ∀ (κ : Type) (T : FockTraceClass (ℕ × κ)),IsDensity T → IsSeparable (C.tensor κ T) :=
  @Inflation.theorem1

theorem theorem1 :
  ∀ (d : UltravioletData) (a cK : ℝ),
    (0<a) →
    (0≤cK) →
    (d.rInf ≠ 0) →
    (a≤d.xStar) →
    (LocallyIntervalIntegrableOnIci (fun u => d.r u/u) a) →
    (LocallyIntervalIntegrableOnIci d.coefficients.KoscRot a) →
    (Tendsto d.r atTop (𝓝 d.rInf)) →
    (∀ x≥a,d.Gtilde x=
    (d.r x/(2*x)) • BS4.kBS4+(1/x) • d.Kosc x+d.Krem x) →
    (∀ x≥a,ImproperIntegrableAtTop d.coefficients.KoscRot x) →
    (IntegrableOn d.Krem (Ici a)) →
    (IntegrableOn (fun u => |d.r u-d.rInf|/u) (Ici a)) →
    (Tendsto d.epsUV atTop (𝓝 (0:ℝ))) →
    (∀ u≥a,‖d.P u‖*
    (‖d.coefficients.KoscRot u‖+‖d.coefficients.KremRot u‖)≤d.gK u) →
    (∀ u≥a,0≤d.gK u) →
    (IntegrableOn d.gK (Ici a)) →
    (∀ t≥a,(∫ u in Ici t,d.gK u)≤cK*(d.epsOsc t+d.epsRem t)) →
    (LocallyIntegrableOn d.coefficients.rawGenerator (Ioi (0:ℝ)) volume) →
    (∀ᵐ t,0<t → (d.coefficients.rawGenerator t).transpose*omega4+
    omega4*d.coefficients.rawGenerator t=0) →
    ∃ W : ℝ → Mat4,∃ M : ℝ → PositiveModes,
      (LocallyACMatrixOnIoi W 0) ∧
      (∀ᵐ x,0<x → HasDerivAt W (d.toUV.rawGenerator x*W x) x) ∧
      (∀ x>0,IsPaperSymplectic (W x)) ∧
      (Tendsto (fun x => (d.toUV.rawFrame x)⁻¹*W x) atTop (𝓝 (1:Mat4))) ∧
      (GeneralUVPositiveFrequencyBoundary d.toUV M) ∧
      (∀ B,GeneralUVPositiveFrequencyBoundary d.toUV B → ∀ x>0,B x=M x) ∧
      (∀ x>0,modeCovariance (M x)=symplecticVacuumCovariance (W x)) ∧
      (∀ x>0,
    (M x).conjTranspose*complexify4 omega4*M x=(-Complex.I) • (1:CMat2) ∧
    (M x).transpose*complexify4 omega4*M x=0) ∧
      (RawPropagatorBoundary d.toUV.rawGenerator (fundamentalFlow W)) ∧
      (∀ S,RawPropagatorBoundary d.toUV.rawGenerator S →
    ∀ x>0,∀ t>0,S x t=fundamentalFlow W x t) ∧
      (∀ x t u : ℝ,0<t →
    fundamentalFlow W x t*fundamentalFlow W t u=fundamentalFlow W x u) ∧
      (∀ x>0,∀ t>0,
    fundamentalFlow W x t*modeCovariance (M t)*(fundamentalFlow W x t).transpose=modeCovariance (M x)) ∧
      (∀ x>0,(covariance4Uncertainty (modeCovariance (M x))).PosSemidef) ∧
      (∀ VE : Mat2,VE.PosSemidef →
    ∀ (Sigma : ℝ → Mat4) (epsIn : ℝ → ℝ),
      (∀ t≥a,‖Sigma t-(1/2:ℝ) • (1:Mat4)‖≤epsIn t) →
      Tendsto epsIn atTop (𝓝 (0:ℝ)) → ∀ x>0,
      ∃ C Cy Csigma t0 : ℝ,0≤C ∧ 0≤Cy ∧ 0≤Csigma ∧ 0<t0 ∧ x≤t0 ∧
        ∀ t≥t0,
          (|flowResponse W x (periodShift d.rInf t)-flowResponse W x t|+
            |Matrix.det (flowNoise W VE x (periodShift d.rInf t))-Matrix.det (flowNoise W VE x t)|≤C*d.epsUV t) ∧
          (|flowResponse W x (periodShift d.rInf t)-flowResponse W x t|+
            |Real.sqrt (Matrix.det (flowNoise W VE x (periodShift d.rInf t)))-
              Real.sqrt (Matrix.det (flowNoise W VE x t))|≤Cy*d.epsUV t) ∧
          ‖fundamentalFlow W x t*Sigma t*(fundamentalFlow W x t).transpose-modeCovariance (M x)‖≤
            Csigma*(d.epsUV t+epsIn t)) ∧
      (∀ (Sigma : ℝ → Mat4) (epsIn : ℝ → ℝ),
    (∀ t≥a,‖Sigma t-(1/2:ℝ) • (1:Mat4)‖≤epsIn t) →
    Tendsto epsIn atTop (𝓝 (0:ℝ)) → ∀ x>0,
    Tendsto (fun t => fundamentalFlow W x t*Sigma t*(fundamentalFlow W x t).transpose)
      atTop (𝓝 (modeCovariance (M x)))) ∧
      (∀ VE : Mat2,IsQuantumCovariance VE → ∀ x>0,∀ t>0,
    (msGaussianCPMatrix (systemBlock (fundamentalFlow W x t))
      (environmentBlock (fundamentalFlow W x t)) VE).PosSemidef) ∧
      (∀ VE : Mat2,VE.PosSemidef → ∀ x>0,InvariantPeriodicity d W VE x) :=
  @Inflation.theorem2

/-- Source statement of the new asymptotic modulation theorem. Its full
proof status is recorded in docs/ModulationStatus.json. -/
def theorem2Statement : Prop := Modulation.AsymptoticModulationTheorem2

/-- Completed preparation-limit assertion of the manuscript's Theorem 2. -/
theorem theorem2_preparation_limit (r m : ℝ) (hr : r ≠ 0) (_hm : 0 ≤ m) :
    ∃ W : ℝ → Mat4,Modulation.NormalizedPhysicalFlow r m W ∧
      ∀ ell>0,Tendsto (Modulation.relativeResponse W ell) atTop
        (𝓝 (Modulation.rowInvariant (Modulation.observeRow (W ell)))) :=
  Modulation.physical_preparation_limit_exists r m hr

/-- Ordered-limit closure with the Legendre/Fourier and late-projection
connection evidence explicit in the mathematical interface. -/
theorem theorem2_with_connection_data (r m : ℝ) (hr : r ≠ 0)
    (W : ℝ → Mat4) (hW : Modulation.NormalizedPhysicalFlow r m W)
    (evidence : Modulation.AnalyticConnectionEvidence r W) :
    (∀ ell>0,Tendsto (Modulation.relativeResponse W ell) atTop
      (𝓝 (Modulation.rowInvariant (Modulation.observeRow (W ell))))) ∧
    Tendsto (fun ell => Modulation.rowInvariant (Modulation.observeRow (W ell)))
      (𝓝[>] (0:ℝ)) (𝓝 (Modulation.sech (Real.pi*|r|/2))) :=
  Modulation.theorem2_from_analytic_connection r m hr W hW evidence

/-- The complete constant-turn modulation theorem with its source parameter
 domain and ultraviolet-then-late order of limits. -/
theorem theorem2 : theorem2Statement := Modulation.physical_modulation_theorem

/-- Appendix E29, with common thresholds for both scales and every strict
 subgap decay exponent. -/
theorem theorem2_finite_scale (r m gamma : ℝ) (hr : r ≠ 0)
    (hg0 : 0<gamma) (hg : gamma<Modulation.decayGap r m) (W : ℝ → Mat4)
    (hW : Modulation.NormalizedPhysicalFlow r m W) :
    ∃ C1 C2 ell0 t0 : ℝ,0≤C1 ∧ 0≤C2 ∧ 0<ell0 ∧ 0<t0 ∧
      ∀ ell t : ℝ,0<ell → ell≤ell0 → t0≤t →
        |Modulation.relativeResponse W ell t-Modulation.sech (Real.pi*|r|/2)|≤C1/t+C2*ell^gamma :=
  Modulation.physical_two_scale_estimate r m gamma hr hg0 hg W hW

/-- Equation 66 with its original correlated covariance and a proved positive
 denominator, uniformly for kick strengths in a prescribed bounded interval. -/
theorem equation66_error (r m : ℝ) (hr : r ≠ 0)
    (W : ℝ → Mat4) (hW : Modulation.NormalizedPhysicalFlow r m W) (G : ℝ) (hG : 0≤G) :
    ∃ C t0 : ℝ,0≤C ∧ 0<t0 ∧ ∀ ell t g : ℝ,0<ell → t0≤t → |g|≤G →
      0<((fundamentalFlow W ell t)*symplecticVacuumCovariance (W t)*
        (fundamentalFlow W ell t).transpose) Features.q Features.q ∧
      |Modulation.physicalFeatureSignal W ell t g-Modulation.physicalFeatureLeading W ell t g|≤C*|g|/t :=
  Modulation.physical_feature_bounded_strength_remainder r m hr W hW G hG

/-- The finite-preparation physical envelope has the stated logarithmic
 harmonic with a controlled inverse-preparation remainder. -/
theorem harmonic_envelope_error (r m : ℝ) (hr : r ≠ 0)
    (W : ℝ → Mat4) (hW : Modulation.NormalizedPhysicalFlow r m W) (ell : ℝ) (hell : 0<ell) :
    ∃ psi C t0 : ℝ,0≤C ∧ 0<t0 ∧ ∀ t≥t0,
      |Modulation.featureEnvelopeFraction (Modulation.observeRow (fundamentalFlow W ell t))-
        (1/2+(Modulation.rowInvariant (Modulation.observeRow (W ell))/2)*Real.cos (r*Real.log t+psi))|≤C/t :=
  Modulation.physical_harmonic_envelope_rate r m hr W hW ell hell

end Inflation.Cosmology

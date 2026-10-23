import Inflation.Theorems
import Inflation.Features.HarmonicStatistics
import Inflation.Features.ResponseRows
import Inflation.Features.CorrelatedState

/-! Public names aligned to the 26-page collaborator manuscript dated October 10, 2026.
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

end Inflation.Cosmology

import Inflation.Ultraviolet.Corollaries
import Inflation.Gaussian.FiniteEnergy
import Inflation.Bosonic.GaussianRetainedDilation
import Inflation.Bosonic.NoiseSplitMeasurement
import Inflation.Bosonic.RankOneGaussianIntegral

/-! # Main results

The compatibility name theorem1 is an operational entanglement-breaking statement for every input
and external reference. The compatibility name theorem2 constructs a single ultraviolet fundamental
matrix and Bunch-Davies mode family, together with state and channel estimates.
The preparation covariance family and fixed environment are independent.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation
open Bosonic Bosonic.FockTraceClass MeasureTheory Set Filter Topology
open scoped Matrix.Norms.L2Operator ComplexOrder ENNReal

/-- Compatibility API for Proposition 1 in the October 10 collaborator manuscript. -/
theorem theorem1 :
  ∀ (C : FockChannel ℕ ℕ) (data : GaussianChannel1)
    (hC : ActualGaussianWeylLaw C data.X data.Y) (hCP : data.Physical)
    (ht : Matrix.det data.X≤0),
    ∀ (κ : Type) (T : FockTraceClass (ℕ × κ)),IsDensity T → IsSeparable (C.tensor κ T) :=
  @Bosonic.original_nonpositive_response_all_reference_separable

/-- Compatibility API for current Theorem 1. Covariance convergence and invariant preparation periodicity.
All source assumptions and the scope of constants are explicit. -/
theorem theorem2 :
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
      (∀ VE : Mat2,VE.PosSemidef → ∀ x>0,InvariantPeriodicity d W VE x) := by
  intro d a cK h_xMin_pos h_cK_nonneg h_rInf_ne_zero h_xStar_mem h_turnLocallyIntegrable
    h_oscillatoryLocallyIntegrable h_r_tends h_decomposition h_oscillatoryPrimitiveExists
    h_remIntegrable h_turnIntegrable h_epsUV_tends h_multiplierEnvelope h_multiplierNonneg
    h_multiplierIntegrable h_multiplierTail h_rawLocallyIntegrable h_rawHamiltonian
  have hs : UltravioletHypotheses d a cK := {
    xMin_pos := h_xMin_pos
    cK_nonneg := h_cK_nonneg
    rInf_ne_zero := h_rInf_ne_zero
    xStar_mem := h_xStar_mem
    turnLocallyIntegrable := h_turnLocallyIntegrable
    oscillatoryLocallyIntegrable := h_oscillatoryLocallyIntegrable
    r_tends := h_r_tends
    decomposition := h_decomposition
    oscillatoryPrimitiveExists := h_oscillatoryPrimitiveExists
    remIntegrable := h_remIntegrable
    turnIntegrable := h_turnIntegrable
    epsUV_tends := h_epsUV_tends
    multiplierEnvelope := h_multiplierEnvelope
    multiplierNonneg := h_multiplierNonneg
    multiplierIntegrable := h_multiplierIntegrable
    multiplierTail := h_multiplierTail
    rawLocallyIntegrable := h_rawLocallyIntegrable
    rawHamiltonian := h_rawHamiltonian
  }
  obtain ⟨W,M,h,hp⟩ := ultraviolet_state_channel_periodicity d hs
  exact ⟨W, M,
    h.rawAC, h.rawODE, h.symplectic,
    h.normalized, h.independentBD, h.uniqueBD,
    h.BDCovariance, h.BDNormalization, h.rawPropagator,
    h.uniquePropagator, h.flowComposition, h.exactBDTransport,
    h.uncertainty, h.quantitative, h.covarianceConvergence,
    h.channelPhysicality, hp⟩

end Inflation

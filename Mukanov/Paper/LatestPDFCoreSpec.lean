import Mukanov.Persistent.LatestPDFCorollaries
import Mukanov.Bosonic.LatestPDFTheorem1
import Mukanov.Bosonic.OriginalNoiseSplitWeyl
import Mukanov.MS.ModelConstruction

/-! Full-type, latest-PDF-facing specifications. The primary theorem 2
spells out every source assumption and every same-object conclusion.
The predicates below are outputs proved by kernel-checked terms. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mukanov.LatestPDFCoreSpec
open Mukanov Mukanov.Bosonic Mukanov.Bosonic.FockTraceClass MeasureTheory Set Filter Topology
open scoped Matrix.Norms.L2Operator ComplexOrder ENNReal

def Theorem1 : Prop :=
  ∀ (C : FockChannel ℕ ℕ) (data : GaussianChannel1)
    (hC : ActualGaussianWeylLaw C data.X data.Y) (hCP : data.Physical)
    (ht : Matrix.det data.X≤0),
    ∀ (κ : Type) (T : FockTraceClass (ℕ × κ)),IsDensity T → IsSeparable (C.tensor κ T)

theorem theorem1_checked : Theorem1 :=
  @Mukanov.Bosonic.latestPDF_theorem1_all_reference

def Theorem2 : Prop :=
  ∀ (d : LatestPDFUVData) (a cK : ℝ),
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
      (∀ VE : Mat2,VE.PosSemidef → ∀ x>0,LatestPDFInvariantPeriodicity d W VE x)

theorem theorem2_checked : Theorem2 := by
  intro d a cK h_xMin_pos h_cK_nonneg h_rInf_ne_zero h_xStar_mem h_turnLocallyIntegrable h_oscillatoryLocallyIntegrable h_r_tends h_decomposition h_oscillatoryPrimitiveExists h_remIntegrable h_turnIntegrable h_epsUV_tends h_multiplierEnvelope h_multiplierNonneg h_multiplierIntegrable h_multiplierTail h_rawLocallyIntegrable h_rawHamiltonian
  have hs : LatestPDFUVHypotheses d a cK := {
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
  obtain ⟨W,M,h,hp⟩ := latestPDF_theorem2_with_periodicity d hs
  exact ⟨W,M,h.rawAC,h.rawODE,h.symplectic,h.normalized,h.independentBD,h.uniqueBD,h.BDCovariance,h.BDNormalization,h.rawPropagator,h.uniquePropagator,h.flowComposition,h.exactBDTransport,h.uncertainty,h.quantitative,h.covarianceConvergence,h.channelPhysicality,hp⟩

def ExactSupremumBounded : Prop :=
  ∀ {f : ℝ → Mat4} {a t : ℝ}
    (hf : LocallyIntervalIntegrableOnIci f a)
    (hp : ∀ z≥a,ImproperIntegrableAtTop f z) (ht : a≤t),
    BddAbove ((fun z => ‖improperIntegralAtTop f z‖) '' Ici t)

theorem exactSupremumBounded_checked : ExactSupremumBounded :=
  @Mukanov.improper_primitive_norm_bddAbove

def ExactSupremumAntitone : Prop :=
  ∀ {f : ℝ → Mat4} {a : ℝ}
    (hf : LocallyIntervalIntegrableOnIci f a)
    (hp : ∀ z≥a,ImproperIntegrableAtTop f z),
    AntitoneOn (exactOscillatoryTail f) (Ici a)

theorem exactSupremumAntitone_checked : ExactSupremumAntitone :=
  @Mukanov.exactOscillatoryTail_antitone

def IndependentBDUniqueness : Prop :=
  ∀ (d : UVKernelData)
    (hHam : ∀ᵐ x,0<x → (d.rawGenerator x).transpose*omega4+omega4*d.rawGenerator x=0)
    {M N : ℝ → PositiveModes}
    (hM : GeneralUVPositiveFrequencyBoundary d M)
    (hN : GeneralUVPositiveFrequencyBoundary d N),
    ∀ x>0,M x=N x

theorem independentBDUniqueness_checked : IndependentBDUniqueness :=
  @Mukanov.general_positiveFrequency_unique_on_domain

def ExactModeTransport : Prop :=
  ∀ (d : UVKernelData) {W : ℝ → Mat4}
    (hW : LocallyACMatrixOnIoi W 0)
    (hdW : ∀ᵐ x,0<x → HasDerivAt W (d.rawGenerator x*W x) x)
    (hSym : ∀ x>0,IsPaperSymplectic (W x))
    (hHam : ∀ᵐ x,0<x → (d.rawGenerator x).transpose*omega4+omega4*d.rawGenerator x=0)
    (htW : Tendsto (fun x => (d.rawFrame x)⁻¹*W x) atTop (𝓝 (1:Mat4)))
    {M : ℝ → PositiveModes} (hM : GeneralUVPositiveFrequencyBoundary d M)
    {x t : ℝ} (hx : 0<x) (ht : 0<t),
    complexify4 (fundamentalFlow W x t)*M t=M x

theorem exactModeTransport_checked : ExactModeTransport :=
  @Mukanov.general_positiveFrequency_exact_transport

def IndependentRawGenerator : Prop :=
  ∀ (d : LatestPDFUVData) (G : ℝ → Mat4)
    (hG : ∀ x>0,d.Gtilde x=(d.toUV.freeFrame x)⁻¹*(G x+omega4)*d.toUV.freeFrame x),
    ∀ x>0,G x=d.toUV.rawGenerator x

theorem independentRawGenerator_checked : IndependentRawGenerator :=
  @Mukanov.latestPDF_raw_generator_identification

def RetainedChannelWeyl : Prop :=
  ∀ (U : JointFockUnitary) (S : JointPhaseMatrix)
    (hU : ImplementsJoint U S) (rho : FockDensity (ℕ × ℕ)) (V : JointPhaseMatrix)
    (hW : ∀ a : JointQuadratureDirection, densityWeylCharacteristic rho a=
      Complex.exp ((-jointQuadraticForm V a/2 : ℝ):ℂ)),
    ActualGaussianWeylLaw (retainedDilation U (ofDensity rho) ⟨rho.positive,rho.trace_one⟩)
      (systemBlock S) (msChannelNoise (environmentBlock S) (block22 V))

theorem retainedChannelWeyl_checked : RetainedChannelWeyl :=
  @Mukanov.Bosonic.actual_gaussian_retained_dilation

def PureChannelWeyl : Prop :=
  ∀ (U : JointFockUnitary) (S : JointPhaseMatrix)
    (hU : ImplementsJoint U S),
    ActualGaussianWeylLaw (preparedDilation U numberVacuum number_vacuum_density)
      (systemBlock S) (msChannelNoise (environmentBlock S) ((1/2 : ℝ) • (1 : Mat2)))

theorem pureChannelWeyl_checked : PureChannelWeyl :=
  @Mukanov.Bosonic.actual_pure_environment_dilation

def UniqueActualChannel : Prop :=
  ∀ (C D : FockChannel ℕ ℕ) (X Y : OnePhaseMatrix)
    (hC : ActualGaussianWeylLaw C X Y) (hD : ActualGaussianWeylLaw D X Y),
    C=D

theorem uniqueActualChannel_checked : UniqueActualChannel :=
  @Mukanov.Bosonic.actual_gaussian_weyl_unique

def AllRankMomentLaw : Prop :=
  ∀ (C : FockChannel ℕ ℕ) (Phi : GaussianChannel1)
    (hC : ActualGaussianWeylLaw C Phi.X Phi.Y) (_hCP : Phi.Physical),
    HasJointMomentLaw C Phi.X Phi.Y

theorem allRankMomentLaw_checked : AllRankMomentLaw :=
  @Mukanov.Bosonic.actual_gaussian_all_rank_moment_law

def OriginalCPFactorization : Prop :=
  ∀ {A B sigmaE : Mat2} (h : TopLeftSymplecticIdentity A B),
    msGaussianCPMatrix A B sigmaE =
      complexify2 B * covarianceUncertaintyMatrix sigmaE *
        (complexify2 B).conjTranspose

theorem originalCPFactorization_checked : OriginalCPFactorization :=
  @Mukanov.ms_gaussian_cp_factorization

def ActualEBScalarEquivalence : Prop :=
  ∀ (C : FockChannel ℕ ℕ) (Phi : GaussianChannel1)
    (hC : ActualGaussianWeylLaw C Phi.X Phi.Y) (hCP : Phi.Physical),
    C.IsEntanglementBreaking ↔ Phi.toOneModeGaussianData.GaussianEBScalar

theorem actualEBScalarEquivalence_checked : ActualEBScalarEquivalence :=
  @Mukanov.Bosonic.actual_gaussian_eb_iff_scalar

def MeasurementNormalization : Prop :=
  ∀ (X Y : Mat2) (hY : Y.PosSemidef)
    (ht : Matrix.det X ≠ 0) (hy : (1+|Matrix.det X|)/2 ≤ Real.sqrt (Matrix.det Y))
    (T : FockTraceClass ℕ),
    Integrable (fun p : ℝ × ℝ => originalSplitWeight X Y hY ht hy p T) ∧
      (∫ p : ℝ × ℝ, originalSplitWeight X Y hY ht hy p T)=trace T

theorem measurementNormalization_checked : MeasurementNormalization :=
  @Mukanov.Bosonic.original_split_weights_normalized

def MeasurementPositivity : Prop :=
  ∀ (X Y : Mat2) (hY : Y.PosSemidef)
    (ht : Matrix.det X ≠ 0) (hy : (1+|Matrix.det X|)/2 ≤ Real.sqrt (Matrix.det Y))
    (p : ℝ × ℝ) (T : FockTraceClass ℕ) (hT : 0 ≤ T.val),
    0 ≤ originalSplitWeight X Y hY ht hy p T

theorem measurementPositivity_checked : MeasurementPositivity :=
  @Mukanov.Bosonic.original_split_weights_positive

def PreparedDensity : Prop :=
  ∀ (X Y : Mat2) (hY : Y.PosSemidef)
    (hy : (1+|Matrix.det X|)/2 ≤ Real.sqrt (Matrix.det Y)) (p : ℝ × ℝ),
    IsDensity (originalSplitPrepared X Y hY hy p)

theorem preparedDensity_checked : PreparedDensity :=
  @Mukanov.Bosonic.original_split_prepared_density

def ActualMeasurePrepare : Prop :=
  ∀ (C : FockChannel ℕ ℕ) (X Y : Mat2)
    (hC : ActualGaussianWeylLaw C X Y) (hY : Y.PosSemidef)
    (ht : Matrix.det X ≠ 0) (hy : (1+|Matrix.det X|)/2≤Real.sqrt (Matrix.det Y))
    (T : FockTraceClass ℕ),
    Integrable (fun p : ℝ × ℝ => originalSplitWeight X Y hY ht hy p T • originalSplitPrepared X Y hY hy p) ∧
      C.map T=∫ p : ℝ × ℝ,originalSplitWeight X Y hY ht hy p T • originalSplitPrepared X Y hY hy p

theorem actualMeasurePrepare_checked : ActualMeasurePrepare :=
  @Mukanov.Bosonic.latestPDF_measure_prepare_invertible

def MeasurementCharacteristic : Prop :=
  ∀ (C : FockChannel ℕ ℕ) (X Y : Mat2)
    (hC : ActualGaussianWeylLaw C X Y) (hY : Y.PosSemidef) (ht : Matrix.det X ≠ 0)
    (hy : (1+|Matrix.det X|)/2 ≤ Real.sqrt (Matrix.det Y))
    (T : FockTraceClass ℕ) (xi : WeylSpace),
    (∫ p : ℝ × ℝ,
      coherentPhase (weylAmplitude (oneWeylPullback (originalSplitOutcomeResponse X Y) xi)) p *
        originalSplitWeight X Y hY ht hy p T) =
      Complex.exp ((-oneCovarianceForm (originalMeasuredNoise X Y) xi/2 : ℝ):ℂ) *
        fockTrace (T.val * weyl (oneWeylPullback X xi))

theorem measurementCharacteristic_checked : MeasurementCharacteristic :=
  @Mukanov.Bosonic.original_split_measurement_weyl

def SharpMeasurementNormalization : Prop :=
  ∀ (X : Mat2) (hd : Matrix.det X=0) (hX : X ≠ 0)
    (T : FockTraceClass ℕ),
    Integrable (rankOneMeasurementWeight X hd hX T) ∧
      (∫ q : ℝ, rankOneMeasurementWeight X hd hX T q)=trace T

theorem sharpMeasurementNormalization_checked : SharpMeasurementNormalization :=
  @Mukanov.Bosonic.rank_one_measurement_normalization

def SharpPreparedDensity : Prop :=
  ∀ (X Y : Mat2) (hd : Matrix.det X=0) (hX : X ≠ 0)
    (hY : Y.PosSemidef) (hy : 1/2 ≤ Real.sqrt (Matrix.det Y)) (q : ℝ),
    IsDensity (rankOnePreparedState X Y hd hX hY hy q)

theorem sharpPreparedDensity_checked : SharpPreparedDensity :=
  @Mukanov.Bosonic.rank_one_prepared_state_density

def ActualSharpMeasurePrepare : Prop :=
  ∀ (C : FockChannel ℕ ℕ) (X Y : Mat2)
    (hC : ActualGaussianWeylLaw C X Y) (hd : Matrix.det X=0) (hX : X ≠ 0)
    (hY : Y.PosSemidef) (hy : 1/2≤Real.sqrt (Matrix.det Y)) (T : FockTraceClass ℕ),
    Integrable (fun q : ℝ => rankOneMeasurementWeight X hd hX T q • rankOnePreparedState X Y hd hX hY hy q) ∧
      C.map T=∫ q : ℝ,rankOneMeasurementWeight X hd hX T q • rankOnePreparedState X Y hd hX hY hy q

theorem actualSharpMeasurePrepare_checked : ActualSharpMeasurePrepare :=
  @Mukanov.Bosonic.latestPDF_measure_prepare_rank_one

def ZeroResponseReplacer : Prop :=
  ∀ (C : FockChannel ℕ ℕ) (Y : Mat2)
    (hC : ActualGaussianWeylLaw C 0 Y) (T : FockTraceClass ℕ),
    C.map T=trace T • C.map numberVacuum

theorem zeroResponseReplacer_checked : ZeroResponseReplacer :=
  @Mukanov.Bosonic.actual_zero_gaussian_replacer

def FinitePositiveEnergyEquivalence : Prop :=
  ∀ (C : FockChannel ℕ ℕ) (data : GaussianChannel1)
    (hC : ActualGaussianWeylLaw C data.X data.Y) (hCP : data.Physical)
    (n : ℝ) (hn : 0<n),
    C.IsEntanglementBreaking ↔ Real.log ‖C.sourceTMSVOutputPT n hn‖=0

theorem finitePositiveEnergyEquivalence_checked : FinitePositiveEnergyEquivalence :=
  @Mukanov.Bosonic.latestPDF_finite_energy_equivalence

def PositiveHamiltonianEquivalence : Prop :=
  ∀ (C : FockChannel ℕ ℕ) (data : GaussianChannel1)
    (hC : ActualGaussianWeylLaw C data.X data.Y) (hCP : data.Physical)
    (hS : Mat2) (hh : hS.PosDef) (n : ℝ) (hn : 0<n),
    C.IsEntanglementBreaking ↔
      Real.log ‖(hamiltonianInputChannel C hS hh).sourceTMSVOutputPT n hn‖=0

theorem positiveHamiltonianEquivalence_checked : PositiveHamiltonianEquivalence :=
  @Mukanov.Bosonic.latestPDF_positive_hamiltonian_equivalence

def ExactEnergyBudget : Prop :=
  ∀ (C : FockChannel ℕ ℕ) (Phi : GaussianChannel1)
    (hC : ActualGaussianWeylLaw C Phi.X Phi.Y) (hCP : Phi.Physical)
    (h : Mat2) (hh : h.PosDef) (E : ℝ) (hE : 0 < E),
    ∃ (n : ℝ) (hn : 0 < n)
      (he : HasFiniteFockEnergy (hamiltonianPreparedSource h hh n hn).operator),
      n = E/inputHamiltonianFrequency h ∧
      quadraticInputEnergy h (hamiltonianPreparedSource h hh n hn) he - inputHamiltonianFrequency h/2 = E ∧
      (hamiltonianInputChannel C h hh).sourceTMSVOutput n hn =
        C.tensor ℕ (ofDensity (hamiltonianPreparedSource h hh n hn)) ∧
      (Real.log ‖(hamiltonianInputChannel C h hh).sourceTMSVOutputPT n hn‖ = 0 ↔
        C.IsEntanglementBreaking)

theorem exactEnergyBudget_checked : ExactEnergyBudget :=
  @Mukanov.Bosonic.original_positive_hamiltonian_budget_zero_test

def ConstantCouplingAnalyticSeparation : Prop :=
  ∀ {r m2 xStar ell : ℝ}
    (hr : r ≠ 0) (he : 0 < ell) (hs : ell ≤ xStar),
    let d := msUVData r m2 xStar ell
    let F := msCanonicalF (m2 := m2) hr he hs
    let W := msCanonicalW (m2 := m2) hr he hs
    ∃ x > msTailCutoff r ell, 0 < x ∧ ‖F x-1‖ < (1/2 : ℝ) ∧
      (∀ phi : ℝ, Tendsto
        (fun j => fundamentalFlow W x (preparationSubsequence x r phi j) *
          ((1/2 : ℝ) • (1 : Mat4)) *
          (fundamentalFlow W x (preparationSubsequence x r phi j)).transpose)
        atTop (𝓝 (symplecticVacuumCovariance (W x)))) ∧
      (∀ phi : ℝ, Tendsto
        (fun j => flowResponse W x (preparationSubsequence x r phi j)) atTop
        (𝓝 (Matrix.det (systemBlock (W x * bsRotation4 (-d.theta x-phi)))))) ∧
      ¬ ∃ L, Tendsto (flowResponse W x) atTop (𝓝 L)

theorem constantCouplingAnalyticSeparation_checked : ConstantCouplingAnalyticSeparation :=
  @Mukanov.ms_state_channel_separation

theorem latest_pdf_theorems_checked : Theorem1 ∧ Theorem2 :=
  ⟨theorem1_checked,theorem2_checked⟩

end Mukanov.LatestPDFCoreSpec

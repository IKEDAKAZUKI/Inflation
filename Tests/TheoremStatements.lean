import Inflation

/-! Independent mathematical specifications of the main results and the
reusable statements that connect the manuscript to the operator model. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace InflationTests
open Inflation Inflation.Bosonic Inflation.Bosonic.FockTraceClass MeasureTheory Set Filter Topology
open scoped Matrix.Norms.L2Operator ComplexOrder ENNReal

def Proposition1Spec : Prop :=
  ∀ (C : FockChannel ℕ ℕ) (data : GaussianChannel1)
    (_hC : ActualGaussianWeylLaw C data.X data.Y) (_hCP : data.Physical)
    (_ht : Matrix.det data.X≤0),
    ∀ (κ : Type) (T : FockTraceClass (ℕ × κ)),IsDensity T → IsSeparable (C.tensor κ T)

theorem proposition1_specification : Proposition1Spec :=
  @Inflation.Cosmology.proposition1

def UltravioletTheoremSpec : Prop :=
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
    (Tendsto d.epsUV atTop (𝓝 (0 : ℝ))) →
    (∀ u≥a,‖d.P u‖*
    (‖d.coefficients.KoscRot u‖+‖d.coefficients.KremRot u‖)≤d.gK u) →
    (∀ u≥a,0≤d.gK u) →
    (IntegrableOn d.gK (Ici a)) →
    (∀ t≥a,(∫ u in Ici t,d.gK u)≤cK*(d.epsOsc t+d.epsRem t)) →
    (LocallyIntegrableOn d.coefficients.rawGenerator (Ioi (0 : ℝ)) volume) →
    (∀ᵐ t,0<t → (d.coefficients.rawGenerator t).transpose*omega4+
    omega4*d.coefficients.rawGenerator t=0) →
    ∃ W : ℝ → Mat4,∃ M : ℝ → PositiveModes,
      (LocallyACMatrixOnIoi W 0) ∧
      (∀ᵐ x,0<x → HasDerivAt W (d.toUV.rawGenerator x*W x) x) ∧
      (∀ x>0,IsPaperSymplectic (W x)) ∧
      (Tendsto (fun x => (d.toUV.rawFrame x)⁻¹*W x) atTop (𝓝 (1 : Mat4))) ∧
      (GeneralUVPositiveFrequencyBoundary d.toUV M) ∧
      (∀ B,GeneralUVPositiveFrequencyBoundary d.toUV B → ∀ x>0,B x=M x) ∧
      (∀ x>0,modeCovariance (M x)=symplecticVacuumCovariance (W x)) ∧
      (∀ x>0,
    (M x).conjTranspose*complexify4 omega4*M x=(-Complex.I) • (1 : CMat2) ∧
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
      (∀ t≥a,‖Sigma t-(1/2 : ℝ) • (1 : Mat4)‖≤epsIn t) →
      Tendsto epsIn atTop (𝓝 (0 : ℝ)) → ∀ x>0,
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
    (∀ t≥a,‖Sigma t-(1/2 : ℝ) • (1 : Mat4)‖≤epsIn t) →
    Tendsto epsIn atTop (𝓝 (0 : ℝ)) → ∀ x>0,
    Tendsto (fun t => fundamentalFlow W x t*Sigma t*(fundamentalFlow W x t).transpose)
      atTop (𝓝 (modeCovariance (M x)))) ∧
      (∀ VE : Mat2,IsQuantumCovariance VE → ∀ x>0,∀ t>0,
    (msGaussianCPMatrix (systemBlock (fundamentalFlow W x t))
      (environmentBlock (fundamentalFlow W x t)) VE).PosSemidef) ∧
      (∀ VE : Mat2,VE.PosSemidef → ∀ x>0,InvariantPeriodicity d W VE x)

theorem ultraviolet_theorem_specification : UltravioletTheoremSpec :=
  @Inflation.Cosmology.theorem1

def ExactSupremumBoundedSpec : Prop :=
  ∀ {f : ℝ → Mat4} {a t : ℝ}
    (_hf : LocallyIntervalIntegrableOnIci f a)
    (_hp : ∀ z≥a,ImproperIntegrableAtTop f z) (_ht : a≤t),
    BddAbove ((fun z => ‖improperIntegralAtTop f z‖) '' Ici t)

theorem exactSupremumBounded_specification : ExactSupremumBoundedSpec :=
  @Inflation.improper_primitive_norm_bddAbove

def ExactSupremumAntitoneSpec : Prop :=
  ∀ {f : ℝ → Mat4} {a : ℝ}
    (_hf : LocallyIntervalIntegrableOnIci f a)
    (_hp : ∀ z≥a,ImproperIntegrableAtTop f z),
    AntitoneOn (exactOscillatoryTail f) (Ici a)

theorem exactSupremumAntitone_specification : ExactSupremumAntitoneSpec :=
  @Inflation.exactOscillatoryTail_antitone

def IndependentBDUniquenessSpec : Prop :=
  ∀ (d : UVKernelData)
    (_hHam : ∀ᵐ x,0<x → (d.rawGenerator x).transpose*omega4+omega4*d.rawGenerator x=0)
    {M N : ℝ → PositiveModes}
    (_hM : GeneralUVPositiveFrequencyBoundary d M)
    (_hN : GeneralUVPositiveFrequencyBoundary d N),
    ∀ x>0,M x=N x

theorem independentBDUniqueness_specification : IndependentBDUniquenessSpec :=
  @Inflation.general_positiveFrequency_unique_on_domain

def ExactModeTransportSpec : Prop :=
  ∀ (d : UVKernelData) {W : ℝ → Mat4}
    (_hW : LocallyACMatrixOnIoi W 0)
    (_hdW : ∀ᵐ x,0<x → HasDerivAt W (d.rawGenerator x*W x) x)
    (_hSym : ∀ x>0,IsPaperSymplectic (W x))
    (_hHam : ∀ᵐ x,0<x → (d.rawGenerator x).transpose*omega4+omega4*d.rawGenerator x=0)
    (_htW : Tendsto (fun x => (d.rawFrame x)⁻¹*W x) atTop (𝓝 (1 : Mat4)))
    {M : ℝ → PositiveModes} (_hM : GeneralUVPositiveFrequencyBoundary d M)
    {x t : ℝ} (_hx : 0<x) (_ht : 0<t),
    complexify4 (fundamentalFlow W x t)*M t=M x

theorem exactModeTransport_specification : ExactModeTransportSpec :=
  @Inflation.general_positiveFrequency_exact_transport

def IndependentRawGeneratorSpec : Prop :=
  ∀ (d : UltravioletData) (G : ℝ → Mat4)
    (_hG : ∀ x>0,d.Gtilde x=(d.toUV.freeFrame x)⁻¹*(G x+omega4)*d.toUV.freeFrame x),
    ∀ x>0,G x=d.toUV.rawGenerator x

theorem independentRawGenerator_specification : IndependentRawGeneratorSpec :=
  @Inflation.raw_generator_of_interaction_identity

def RetainedChannelWeylSpec : Prop :=
  ∀ (U : JointFockUnitary) (S : JointPhaseMatrix)
    (_hU : ImplementsJoint U S) (rho : FockDensity (ℕ × ℕ)) (V : JointPhaseMatrix)
    (_hW : ∀ a : JointQuadratureDirection, densityWeylCharacteristic rho a=
      Complex.exp ((-jointQuadraticForm V a/2 : ℝ) : ℂ)),
    ActualGaussianWeylLaw (retainedDilation U (ofDensity rho) ⟨rho.positive,rho.trace_one⟩)
      (systemBlock S) (msChannelNoise (environmentBlock S) (block22 V))

theorem retainedChannelWeyl_specification : RetainedChannelWeylSpec :=
  @Inflation.Bosonic.actual_gaussian_retained_dilation

def PureChannelWeylSpec : Prop :=
  ∀ (U : JointFockUnitary) (S : JointPhaseMatrix)
    (_hU : ImplementsJoint U S),
    ActualGaussianWeylLaw (preparedDilation U numberVacuum number_vacuum_density)
      (systemBlock S) (msChannelNoise (environmentBlock S) ((1/2 : ℝ) • (1 : Mat2)))

theorem pureChannelWeyl_specification : PureChannelWeylSpec :=
  @Inflation.Bosonic.actual_pure_environment_dilation

def UniqueActualChannelSpec : Prop :=
  ∀ (C D : FockChannel ℕ ℕ) (X Y : OnePhaseMatrix)
    (_hC : ActualGaussianWeylLaw C X Y) (_hD : ActualGaussianWeylLaw D X Y),
    C=D

theorem uniqueActualChannel_specification : UniqueActualChannelSpec :=
  @Inflation.Bosonic.actual_gaussian_weyl_unique

def AllRankMomentLawSpec : Prop :=
  ∀ (C : FockChannel ℕ ℕ) (Phi : GaussianChannel1)
    (_hC : ActualGaussianWeylLaw C Phi.X Phi.Y) (_hCP : Phi.Physical),
    HasJointMomentLaw C Phi.X Phi.Y

theorem allRankMomentLaw_specification : AllRankMomentLawSpec :=
  @Inflation.Bosonic.actual_gaussian_all_rank_moment_law

def OriginalCPFactorizationSpec : Prop :=
  ∀ {A B sigmaE : Mat2} (_h : TopLeftSymplecticIdentity A B),
    msGaussianCPMatrix A B sigmaE =
      complexify2 B * covarianceUncertaintyMatrix sigmaE *
        (complexify2 B).conjTranspose

theorem originalCPFactorization_specification : OriginalCPFactorizationSpec :=
  @Inflation.ms_gaussian_cp_factorization

def ActualEBScalarEquivalenceSpec : Prop :=
  ∀ (C : FockChannel ℕ ℕ) (Phi : GaussianChannel1)
    (_hC : ActualGaussianWeylLaw C Phi.X Phi.Y) (_hCP : Phi.Physical),
    C.IsEntanglementBreaking ↔ Phi.toOneModeGaussianData.GaussianEBScalar

theorem actualEBScalarEquivalence_specification : ActualEBScalarEquivalenceSpec :=
  @Inflation.Bosonic.actual_gaussian_eb_iff_scalar

def MeasurementNormalizationSpec : Prop :=
  ∀ (X Y : Mat2) (hY : Y.PosSemidef)
    (ht : Matrix.det X ≠ 0) (hy : (1+|Matrix.det X|)/2 ≤ Real.sqrt (Matrix.det Y))
    (T : FockTraceClass ℕ),
    Integrable (fun p : ℝ × ℝ => originalSplitWeight X Y hY ht hy p T) ∧
      (∫ p : ℝ × ℝ, originalSplitWeight X Y hY ht hy p T)=trace T

theorem measurementNormalization_specification : MeasurementNormalizationSpec :=
  @Inflation.Bosonic.original_split_weights_normalized

def MeasurementPositivitySpec : Prop :=
  ∀ (X Y : Mat2) (hY : Y.PosSemidef)
    (ht : Matrix.det X ≠ 0) (hy : (1+|Matrix.det X|)/2 ≤ Real.sqrt (Matrix.det Y))
    (p : ℝ × ℝ) (T : FockTraceClass ℕ) (_hT : 0 ≤ T.val),
    0 ≤ originalSplitWeight X Y hY ht hy p T

theorem measurementPositivity_specification : MeasurementPositivitySpec :=
  @Inflation.Bosonic.original_split_weights_positive

def PreparedDensitySpec : Prop :=
  ∀ (X Y : Mat2) (hY : Y.PosSemidef)
    (hy : (1+|Matrix.det X|)/2 ≤ Real.sqrt (Matrix.det Y)) (p : ℝ × ℝ),
    IsDensity (originalSplitPrepared X Y hY hy p)

theorem preparedDensity_specification : PreparedDensitySpec :=
  @Inflation.Bosonic.original_split_prepared_density

def ActualMeasurePrepareSpec : Prop :=
  ∀ (C : FockChannel ℕ ℕ) (X Y : Mat2)
    (hC : ActualGaussianWeylLaw C X Y) (hY : Y.PosSemidef)
    (ht : Matrix.det X ≠ 0) (hy : (1+|Matrix.det X|)/2≤Real.sqrt (Matrix.det Y))
    (T : FockTraceClass ℕ),
    Integrable (fun p : ℝ × ℝ => originalSplitWeight X Y hY ht hy p T • originalSplitPrepared X Y hY hy p) ∧
      C.map T=∫ p : ℝ × ℝ,originalSplitWeight X Y hY ht hy p T • originalSplitPrepared X Y hY hy p

theorem actualMeasurePrepare_specification : ActualMeasurePrepareSpec :=
  @Inflation.Bosonic.actual_gaussian_original_split_integral

def MeasurementCharacteristicSpec : Prop :=
  ∀ (C : FockChannel ℕ ℕ) (X Y : Mat2)
    (_hC : ActualGaussianWeylLaw C X Y) (hY : Y.PosSemidef) (ht : Matrix.det X ≠ 0)
    (hy : (1+|Matrix.det X|)/2 ≤ Real.sqrt (Matrix.det Y))
    (T : FockTraceClass ℕ) (xi : WeylSpace),
    (∫ p : ℝ × ℝ,
      coherentPhase (weylAmplitude (oneWeylPullback (originalSplitOutcomeResponse X Y) xi)) p *
        originalSplitWeight X Y hY ht hy p T) =
      Complex.exp ((-oneCovarianceForm (originalMeasuredNoise X Y) xi/2 : ℝ) : ℂ) *
        fockTrace (T.val * weyl (oneWeylPullback X xi))

theorem measurementCharacteristic_specification : MeasurementCharacteristicSpec :=
  @Inflation.Bosonic.original_split_measurement_weyl

def SharpMeasurementNormalizationSpec : Prop :=
  ∀ (X : Mat2) (hd : Matrix.det X=0) (hX : X ≠ 0)
    (T : FockTraceClass ℕ),
    Integrable (rankOneMeasurementWeight X hd hX T) ∧
      (∫ q : ℝ, rankOneMeasurementWeight X hd hX T q)=trace T

theorem sharpMeasurementNormalization_specification : SharpMeasurementNormalizationSpec :=
  @Inflation.Bosonic.rank_one_measurement_normalization

def SharpPreparedDensitySpec : Prop :=
  ∀ (X Y : Mat2) (hd : Matrix.det X=0) (hX : X ≠ 0)
    (hY : Y.PosSemidef) (hy : 1/2 ≤ Real.sqrt (Matrix.det Y)) (q : ℝ),
    IsDensity (rankOnePreparedState X Y hd hX hY hy q)

theorem sharpPreparedDensity_specification : SharpPreparedDensitySpec :=
  @Inflation.Bosonic.rank_one_prepared_state_density

def ActualSharpMeasurePrepareSpec : Prop :=
  ∀ (C : FockChannel ℕ ℕ) (X Y : Mat2)
    (hC : ActualGaussianWeylLaw C X Y) (hd : Matrix.det X=0) (hX : X ≠ 0)
    (hY : Y.PosSemidef) (hy : 1/2≤Real.sqrt (Matrix.det Y)) (T : FockTraceClass ℕ),
    Integrable (fun q : ℝ => rankOneMeasurementWeight X hd hX T q • rankOnePreparedState X Y hd hX hY hy q) ∧
      C.map T=∫ q : ℝ,rankOneMeasurementWeight X hd hX T q • rankOnePreparedState X Y hd hX hY hy q

theorem actualSharpMeasurePrepare_specification : ActualSharpMeasurePrepareSpec :=
  @Inflation.Bosonic.actual_rank_one_state_weighted_integral

def ZeroResponseReplacerSpec : Prop :=
  ∀ (C : FockChannel ℕ ℕ) (Y : Mat2)
    (_hC : ActualGaussianWeylLaw C 0 Y) (T : FockTraceClass ℕ),
    C.map T=trace T • C.map numberVacuum

theorem zeroResponseReplacer_specification : ZeroResponseReplacerSpec :=
  @Inflation.Bosonic.actual_zero_gaussian_replacer

def FinitePositiveEnergyEquivalenceSpec : Prop :=
  ∀ (C : FockChannel ℕ ℕ) (data : GaussianChannel1)
    (_hC : ActualGaussianWeylLaw C data.X data.Y) (_hCP : data.Physical)
    (n : ℝ) (hn : 0<n),
    C.IsEntanglementBreaking ↔ Real.log ‖C.sourceTMSVOutputPT n hn‖=0

theorem finitePositiveEnergyEquivalence_specification : FinitePositiveEnergyEquivalenceSpec :=
  @Inflation.Bosonic.finite_energy_eb_iff

def PositiveHamiltonianEquivalenceSpec : Prop :=
  ∀ (C : FockChannel ℕ ℕ) (data : GaussianChannel1)
    (_hC : ActualGaussianWeylLaw C data.X data.Y) (_hCP : data.Physical)
    (hS : Mat2) (hh : hS.PosDef) (n : ℝ) (hn : 0<n),
    C.IsEntanglementBreaking ↔
      Real.log ‖(hamiltonianInputChannel C hS hh).sourceTMSVOutputPT n hn‖=0

theorem positiveHamiltonianEquivalence_specification : PositiveHamiltonianEquivalenceSpec :=
  @Inflation.Bosonic.hamiltonian_energy_eb_iff

def ExactEnergyBudgetSpec : Prop :=
  ∀ (C : FockChannel ℕ ℕ) (Phi : GaussianChannel1)
    (_hC : ActualGaussianWeylLaw C Phi.X Phi.Y) (_hCP : Phi.Physical)
    (h : Mat2) (hh : h.PosDef) (E : ℝ) (_hE : 0 < E),
    ∃ (n : ℝ) (hn : 0 < n)
      (he : HasFiniteFockEnergy (hamiltonianPreparedSource h hh n hn).operator),
      n = E/inputHamiltonianFrequency h ∧
      quadraticInputEnergy h (hamiltonianPreparedSource h hh n hn) he - inputHamiltonianFrequency h/2 = E ∧
      (hamiltonianInputChannel C h hh).sourceTMSVOutput n hn =
        C.tensor ℕ (ofDensity (hamiltonianPreparedSource h hh n hn)) ∧
      (Real.log ‖(hamiltonianInputChannel C h hh).sourceTMSVOutputPT n hn‖ = 0 ↔
        C.IsEntanglementBreaking)

theorem exactEnergyBudget_specification : ExactEnergyBudgetSpec :=
  @Inflation.Bosonic.original_positive_hamiltonian_budget_zero_test

def ConstantCouplingAnalyticSeparationSpec : Prop :=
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

theorem constantCouplingAnalyticSeparation_specification : ConstantCouplingAnalyticSeparationSpec :=
  @Inflation.ms_state_channel_separation

/-- Equation (35) with the same partially transposed trace-class operator. -/
theorem spectral_negativity_specification (C : FockChannel ℕ ℕ) (Phi : GaussianChannel1)
    (hC : ActualGaussianWeylLaw C Phi.X Phi.Y) (hCP : Phi.Physical)
    (n : ℝ) (hn : 0 < n) :
    Real.log ‖C.sourceTMSVOutputPT n hn‖ =
      max 0 (-Real.log (2*Sp4.smallestSymplecticFrequency
        (referencePTCovariance (tmsvOutputCovariance Phi.toOneModeGaussianData n)))) :=
  (finite_energy_spectral_criterion C Phi hC hCP n hn).1

/-- Positive input Hamiltonians preserve the same spectral/output connection. -/
theorem hamiltonian_spectral_specification (C : FockChannel ℕ ℕ) (Phi : GaussianChannel1)
    (hC : ActualGaussianWeylLaw C Phi.X Phi.Y) (hCP : Phi.Physical)
    (h : Mat2) (hh : h.PosDef) (n : ℝ) (hn : 0 < n) :
    Real.log ‖(hamiltonianInputChannel C h hh).sourceTMSVOutputPT n hn‖ =
      max 0 (-Real.log (2*Sp4.smallestSymplecticFrequency
        (referencePTCovariance (tmsvOutputCovariance
          (hamiltonianInputGaussianData Phi h).toOneModeGaussianData n)))) :=
  (hamiltonian_energy_spectral_criterion C Phi hC hCP h hh n hn).1

end InflationTests

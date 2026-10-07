import Mukanov.Bosonic.FiniteTurnCertificates
import Mukanov.Bosonic.FiniteTurnChannels
import Mukanov.Bosonic.FiniteTurnClassical
import Mukanov.Bosonic.FiniteTurnDynamics
import Mukanov.Bosonic.PhaseGaugeRegression

/-! Literal original-source statements with their physical inputs and domains. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mukanov.PaperOperationalSpecV44
open Mukanov.Bosonic Mukanov.Bosonic.FockTraceClass Mukanov.Sp4
open MeasureTheory Set Filter Topology InnerProductSpace
open scoped ComplexOrder Matrix.Norms.L2Operator

def OriginalFiniteTurnStableLogNegativity : Prop :=
  ∀ (p : FiniteTurnParameters) (x : FiniteTurnScale)
    (n : ℝ) (hn : 0<n),
    let V := referencePTCovariance (tmsvOutputCovariance (finiteTurnGaussianData p x).toOneModeGaussianData n)
    Real.log ‖(finiteTurnReplacementChannel p x).sourceTMSVOutputPT n hn‖=
      max 0 (-Real.log (2*Real.sqrt (2*Matrix.det V/(Mukanov.Sp4.symplecticDelta V+
        Real.sqrt ((Mukanov.Sp4.symplecticDelta V)^2-4*Matrix.det V)))))

theorem originalFiniteTurnStableLogNegativity_checked : OriginalFiniteTurnStableLogNegativity := @Mukanov.Bosonic.finite_turn_stable_log_negativity

def OriginalFiniteTurnCurvatureDeterminantDerivative : Prop :=
  ∀ (p : FiniteTurnParameters) (N : ℝ),
    HasDerivAt (finiteTurnCurvatureDeterminant p) (finiteTurnCurvatureDetSlope p N) N

theorem originalFiniteTurnCurvatureDeterminantDerivative_checked : OriginalFiniteTurnCurvatureDeterminantDerivative := @Mukanov.Bosonic.finite_turn_curvature_determinant_derivative

def OriginalFiniteTurnCurvatureDeterminantPositive : Prop :=
  ∀ (p : FiniteTurnParameters) (N : ℝ),
    0<finiteTurnCurvatureDeterminant p N

theorem originalFiniteTurnCurvatureDeterminantPositive_checked : OriginalFiniteTurnCurvatureDeterminantPositive := @Mukanov.Bosonic.finite_turn_curvature_determinant_positive

def OriginalOneModePurityDerivative : Prop :=
  ∀ {d : ℝ → ℝ} {v x : ℝ}
    (hd : HasDerivAt d v x) (hp : 0<d x),
    HasDerivAt (fun t => 1/(2*Real.sqrt (d t)))
      (-v/(4*(Real.sqrt (d x))^3)) x

theorem originalOneModePurityDerivative_checked : OriginalOneModePurityDerivative := @Mukanov.Bosonic.one_mode_purity_derivative

def OriginalFiniteTurnOriginalPurityDerivative : Prop :=
  ∀ (p : FiniteTurnParameters) (N : ℝ),
    HasDerivAt (fun t =>
      (fockTrace ((partialTraceDensity (finiteTurnReference p (finiteTurnAtEfold p t))).operator*
        (partialTraceDensity (finiteTurnReference p (finiteTurnAtEfold p t))).operator)).re)
      (-finiteTurnCurvatureDetSlope p N/(4*(Real.sqrt (finiteTurnCurvatureDeterminant p N))^3)) N

theorem originalFiniteTurnOriginalPurityDerivative_checked : OriginalFiniteTurnOriginalPurityDerivative := @Mukanov.Bosonic.finite_turn_original_purity_derivative

def OriginalFiniteTurnReferenceResidualEnclosure : Prop :=
  ∀ (p : FiniteTurnParameters)
    (A R : ℝ → Mat4) (b q delta : ℝ)
    (hA : ∀ t ∈ Icc (finiteN p.epsilon 250) b,
      HasDerivAt A (finiteTurnNGenerator p t*A t+R t) t)
    (hinv : ∀ t ∈ Icc (finiteN p.epsilon 250) b, Matrix.det (A t) ≠ 0)
    (hres : ∀ t ∈ Icc (finiteN p.epsilon 250) b, ‖(A t)⁻¹*R t‖ ≤ q)
    (hinit : ‖(A (finiteN p.epsilon 250))⁻¹-1‖ ≤ delta),
    ∀ t ∈ Icc (finiteN p.epsilon 250) b,
      ‖finiteTurnNFundamental p t-A t‖ ≤
        ‖A t‖*((1+delta)*Real.exp (q*(t-finiteN p.epsilon 250))-1)

theorem originalFiniteTurnReferenceResidualEnclosure_checked : OriginalFiniteTurnReferenceResidualEnclosure := @Mukanov.Bosonic.finite_turn_reference_residual_enclosure

def OriginalFiniteTurnEnvironmentSymmetric : Prop :=
  ∀ (p : FiniteTurnParameters),
    (finiteTurnEnvironmentCovariance p).IsSymm

theorem originalFiniteTurnEnvironmentSymmetric_checked : OriginalFiniteTurnEnvironmentSymmetric := @Mukanov.Bosonic.finite_turn_environment_symmetric

def OriginalFiniteTurnEnvironmentQuantum : Prop :=
  ∀ (p : FiniteTurnParameters),
    IsQuantumCovariance (finiteTurnEnvironmentCovariance p)

theorem originalFiniteTurnEnvironmentQuantum_checked : OriginalFiniteTurnEnvironmentQuantum := @Mukanov.Bosonic.finite_turn_environment_quantum

def OriginalFiniteTurnFlowSymplectic : Prop :=
  ∀ (p : FiniteTurnParameters) (x : FiniteTurnScale),
    IsPaperSymplectic (finiteTurnFlow p x)

theorem originalFiniteTurnFlowSymplectic_checked : OriginalFiniteTurnFlowSymplectic := @Mukanov.Bosonic.finite_turn_flow_symplectic

def OriginalFiniteTurnGaussianPhysical : Prop :=
  ∀ (p : FiniteTurnParameters) (x : FiniteTurnScale),
    (finiteTurnGaussianData p x).Physical

theorem originalFiniteTurnGaussianPhysical_checked : OriginalFiniteTurnGaussianPhysical := @Mukanov.Bosonic.finite_turn_gaussian_physical

def OriginalFiniteTurnOriginalChannelWeyl : Prop :=
  ∀ (p : FiniteTurnParameters) (x : FiniteTurnScale),
    ActualGaussianWeylLaw (finiteTurnReplacementChannel p x)
      (finiteTurnGaussianData p x).X (finiteTurnGaussianData p x).Y

theorem originalFiniteTurnOriginalChannelWeyl_checked : OriginalFiniteTurnOriginalChannelWeyl := @Mukanov.Bosonic.finite_turn_original_channel_weyl

def OriginalFiniteTurnOriginalMixedMoments : Prop :=
  ∀ (p : FiniteTurnParameters) (x : FiniteTurnScale)
    (rho : FockDensity (ℕ × ℕ)) (he : HasFiniteFockEnergy rho.operator),
    HasFiniteFockEnergy (channelOutputDensity (finiteTurnReplacementChannel p x) rho).operator ∧
      HasFockCovariance (channelOutputDensity (finiteTurnReplacementChannel p x) rho).operator
        (channelMomentMean (finiteTurnGaussianData p x).X (densityQuadratureMean rho he))
        (channelMomentCovariance (finiteTurnGaussianData p x).X (finiteTurnGaussianData p x).Y
          (finiteEnergyCovariance rho he))

theorem originalFiniteTurnOriginalMixedMoments_checked : OriginalFiniteTurnOriginalMixedMoments := @Mukanov.Bosonic.finite_turn_original_mixed_moments

def OriginalFiniteTurnOriginalSourceMoments : Prop :=
  ∀ (p : FiniteTurnParameters) (x : FiniteTurnScale)
    (n : ℝ) (hn : 0<n),
    HasFiniteFockEnergy ((finiteTurnReplacementChannel p x).sourceTMSVOutput n hn).val ∧
      HasFockCovariance ((finiteTurnReplacementChannel p x).sourceTMSVOutput n hn).val 0
        (tmsvOutputCovariance (finiteTurnGaussianData p x).toOneModeGaussianData n)

theorem originalFiniteTurnOriginalSourceMoments_checked : OriginalFiniteTurnOriginalSourceMoments := @Mukanov.Bosonic.finite_turn_original_source_moments

def OriginalFiniteTurnOriginalLogNegativity : Prop :=
  ∀ (p : FiniteTurnParameters) (x : FiniteTurnScale)
    (n : ℝ) (hn : 0<n),
    Real.log ‖(finiteTurnReplacementChannel p x).sourceTMSVOutputPT n hn‖=
      max 0 (-Real.log (2*Mukanov.Sp4.smallestSymplecticFrequency
        (referencePTCovariance (tmsvOutputCovariance (finiteTurnGaussianData p x).toOneModeGaussianData n))))

theorem originalFiniteTurnOriginalLogNegativity_checked : OriginalFiniteTurnOriginalLogNegativity := @Mukanov.Bosonic.finite_turn_original_log_negativity

def OriginalFiniteTurnOriginalFiniteEnergyEb : Prop :=
  ∀ (p : FiniteTurnParameters) (x : FiniteTurnScale)
    (n : ℝ) (hn : 0<n),
    Real.log ‖(finiteTurnReplacementChannel p x).sourceTMSVOutputPT n hn‖=0 ↔
      (finiteTurnReplacementChannel p x).IsEntanglementBreaking

theorem originalFiniteTurnOriginalFiniteEnergyEb_checked : OriginalFiniteTurnOriginalFiniteEnergyEb := @Mukanov.Bosonic.finite_turn_original_finite_energy_eb

def OriginalFiniteTurnOriginalNonpositiveResponseEb : Prop :=
  ∀ (p : FiniteTurnParameters) (x : FiniteTurnScale)
    (hresponse : Matrix.det (systemBlock (finiteTurnFlow p x)) ≤ 0),
    (finiteTurnReplacementChannel p x).IsEntanglementBreaking

theorem originalFiniteTurnOriginalNonpositiveResponseEb_checked : OriginalFiniteTurnOriginalNonpositiveResponseEb := @Mukanov.Bosonic.finite_turn_original_nonpositive_response_eb

def OriginalBenchmarkLateNegativity : Prop :=
  let p := originalFiniteTurn
    let x := finiteTurnAtEfold p 6
    Real.log ‖(finiteTurnReplacementChannel p x).sourceTMSVOutputPT (1/5) (by norm_num)‖=
      max 0 (-Real.log (2*Mukanov.Sp4.smallestSymplecticFrequency
        (referencePTCovariance (tmsvOutputCovariance (finiteTurnGaussianData p x).toOneModeGaussianData (1/5)))))

theorem originalBenchmarkLateNegativity_checked : OriginalBenchmarkLateNegativity := @Mukanov.Bosonic.original_benchmark_late_negativity

def OriginalFiniteTurnFlowAtPreparation : Prop :=
  ∀ (p : FiniteTurnParameters),
    finiteTurnFlow p finiteTurnReplacement=1

theorem originalFiniteTurnFlowAtPreparation_checked : OriginalFiniteTurnFlowAtPreparation := @Mukanov.Bosonic.finite_turn_flow_at_preparation

def OriginalFiniteTurnDataAtPreparation : Prop :=
  ∀ (p : FiniteTurnParameters),
    (finiteTurnGaussianData p finiteTurnReplacement).X=1 ∧
      (finiteTurnGaussianData p finiteTurnReplacement).Y=0

theorem originalFiniteTurnDataAtPreparation_checked : OriginalFiniteTurnDataAtPreparation := @Mukanov.Bosonic.finite_turn_data_at_preparation

def OriginalFiniteTurnReplacementIsIdentity : Prop :=
  ∀ (p : FiniteTurnParameters),
    finiteTurnReplacementChannel p finiteTurnReplacement=FockChannel.identity ℕ

theorem originalFiniteTurnReplacementIsIdentity_checked : OriginalFiniteTurnReplacementIsIdentity := @Mukanov.Bosonic.finite_turn_replacement_is_identity

def OriginalFiniteTurnGeneralHamiltonianNegativity : Prop :=
  ∀ (p : FiniteTurnParameters) (x : FiniteTurnScale)
    (h : Mat2) (hh : h.PosDef) (n : ℝ) (hn : 0<n),
    Real.log ‖(hamiltonianInputChannel (finiteTurnReplacementChannel p x) h hh).sourceTMSVOutputPT n hn‖=
      max 0 (-Real.log (2*Mukanov.Sp4.smallestSymplecticFrequency
        (referencePTCovariance (tmsvOutputCovariance
          (hamiltonianInputGaussianData (finiteTurnGaussianData p x) h).toOneModeGaussianData n))))

theorem originalFiniteTurnGeneralHamiltonianNegativity_checked : OriginalFiniteTurnGeneralHamiltonianNegativity := @Mukanov.Bosonic.finite_turn_general_hamiltonian_negativity

def OriginalFiniteTurnEverywhereOde : Prop :=
  ∀ (p : FiniteTurnParameters) {x : ℝ} (hx : 0<x),
    HasDerivAt (finiteTurnFundamental p)
      (finiteTurnRawGenerator p x*finiteTurnFundamental p x) x

theorem originalFiniteTurnEverywhereOde_checked : OriginalFiniteTurnEverywhereOde := @Mukanov.Bosonic.finite_turn_everywhere_ode

def OriginalFiniteTurnOriginalNGenerator : Prop :=
  ∀ (p : FiniteTurnParameters) (N : ℝ),
    (-(1-p.epsilon)*finiteX p.epsilon N) • finiteTurnRawGenerator p (finiteX p.epsilon N)=
      finiteTurnNGenerator p N

theorem originalFiniteTurnOriginalNGenerator_checked : OriginalFiniteTurnOriginalNGenerator := @Mukanov.Bosonic.finite_turn_original_N_generator

def OriginalFiniteTurnOriginalNOde : Prop :=
  ∀ (p : FiniteTurnParameters) (N : ℝ),
    HasDerivAt (finiteTurnNFundamental p)
      (finiteTurnNGenerator p N*finiteTurnNFundamental p N) N

theorem originalFiniteTurnOriginalNOde_checked : OriginalFiniteTurnOriginalNOde := @Mukanov.Bosonic.finite_turn_original_N_ode

def OriginalFiniteTurnOriginalNInitial : Prop :=
  ∀ (p : FiniteTurnParameters),
    finiteTurnNFundamental p (finiteN p.epsilon 250)=1

theorem originalFiniteTurnOriginalNInitial_checked : OriginalFiniteTurnOriginalNInitial := @Mukanov.Bosonic.finite_turn_original_N_initial

def OriginalFiniteTurnReferenceCovarianceDerivative : Prop :=
  ∀ (p : FiniteTurnParameters) (N : ℝ),
    HasDerivAt (fun t => symplecticVacuumCovariance (finiteTurnNFundamental p t))
      (finiteTurnNGenerator p N*symplecticVacuumCovariance (finiteTurnNFundamental p N)+
        symplecticVacuumCovariance (finiteTurnNFundamental p N)*(finiteTurnNGenerator p N).transpose) N

theorem originalFiniteTurnReferenceCovarianceDerivative_checked : OriginalFiniteTurnReferenceCovarianceDerivative := @Mukanov.Bosonic.finite_turn_reference_covariance_derivative

def OriginalFiniteTurnAeHamiltonian : Prop :=
  ∀ (p : FiniteTurnParameters),
    ∀ᵐ x,0<x → (finiteTurnRawGenerator p x).transpose*omega4+
      omega4*finiteTurnRawGenerator p x=0

theorem originalFiniteTurnAeHamiltonian_checked : OriginalFiniteTurnAeHamiltonian := @Mukanov.Bosonic.finite_turn_ae_hamiltonian

def OriginalFiniteTurnInitialValue : Prop :=
  ∀ (p : FiniteTurnParameters),
    finiteTurnFundamental p 250=1 ∧ LocallyACMatrixOnIoi (finiteTurnFundamental p) 0 ∧
      (∀ᵐ x,0<x → HasDerivAt (finiteTurnFundamental p)
        (finiteTurnRawGenerator p x*finiteTurnFundamental p x) x) ∧
      (∀ x>0,IsPaperSymplectic (finiteTurnFundamental p x)) ∧
      (∀ F : ℝ → Mat4, F 250=1 → LocallyACMatrixOnIoi F 0 →
        (∀ᵐ x,0<x → HasDerivAt F (finiteTurnRawGenerator p x*F x) x) →
        ∀ x>0,F x=finiteTurnFundamental p x)

theorem originalFiniteTurnInitialValue_checked : OriginalFiniteTurnInitialValue := @Mukanov.Bosonic.finite_turn_initial_value

def OriginalFiniteTurnFundamentalSymplectic : Prop :=
  ∀ (p : FiniteTurnParameters) (x : FiniteTurnScale),
    IsPaperSymplectic (finiteTurnFundamental p x.val)

theorem originalFiniteTurnFundamentalSymplectic_checked : OriginalFiniteTurnFundamentalSymplectic := @Mukanov.Bosonic.finite_turn_fundamental_symplectic

def OriginalFiniteTurnFrameImplements : Prop :=
  ∀ (p : FiniteTurnParameters) (x : FiniteTurnScale),
    ImplementsJoint (finiteTurnFrame p x) (finiteTurnFundamental p x.val)

theorem originalFiniteTurnFrameImplements_checked : OriginalFiniteTurnFrameImplements := @Mukanov.Bosonic.finite_turn_frame_implements

def OriginalFiniteTurnPropagatorImplements : Prop :=
  ∀ (p : FiniteTurnParameters) (x t : FiniteTurnScale),
    ImplementsJoint (finiteTurnPropagator p x t) (fundamentalFlow (finiteTurnFundamental p) x.val t.val)

theorem originalFiniteTurnPropagatorImplements_checked : OriginalFiniteTurnPropagatorImplements := @Mukanov.Bosonic.finite_turn_propagator_implements

def OriginalFiniteTurnPropagatorIdentity : Prop :=
  ∀ (p : FiniteTurnParameters) (x : FiniteTurnScale),
    finiteTurnPropagator p x x=LinearIsometryEquiv.refl ℂ _

theorem originalFiniteTurnPropagatorIdentity_checked : OriginalFiniteTurnPropagatorIdentity := @Mukanov.Bosonic.finite_turn_propagator_identity

def OriginalFiniteTurnPropagatorComposition : Prop :=
  ∀ (p : FiniteTurnParameters) (x t u : FiniteTurnScale),
    (finiteTurnPropagator p t u).trans (finiteTurnPropagator p x t)=finiteTurnPropagator p x u

theorem originalFiniteTurnPropagatorComposition_checked : OriginalFiniteTurnPropagatorComposition := @Mukanov.Bosonic.finite_turn_propagator_composition

def OriginalFiniteTurnFlowComposition : Prop :=
  ∀ (p : FiniteTurnParameters) (x t u : FiniteTurnScale),
    fundamentalFlow (finiteTurnFundamental p) x.val t.val*
      fundamentalFlow (finiteTurnFundamental p) t.val u.val=
        fundamentalFlow (finiteTurnFundamental p) x.val u.val

theorem originalFiniteTurnFlowComposition_checked : OriginalFiniteTurnFlowComposition := @Mukanov.Bosonic.finite_turn_flow_composition

def OriginalFiniteTurnReferenceCharacteristic : Prop :=
  ∀ (p : FiniteTurnParameters) (x : FiniteTurnScale)
    (a : JointQuadratureDirection),
    densityWeylCharacteristic (finiteTurnReference p x) a=
      Complex.exp ((-jointQuadraticForm (finiteTurnReferenceCovariance p x) a/2 : ℝ):ℂ)

theorem originalFiniteTurnReferenceCharacteristic_checked : OriginalFiniteTurnReferenceCharacteristic := @Mukanov.Bosonic.finite_turn_reference_characteristic

def OriginalFiniteTurnReferenceMoments : Prop :=
  ∀ (p : FiniteTurnParameters) (x : FiniteTurnScale),
    HasFiniteFockEnergy (finiteTurnReference p x).operator ∧
      HasFockCovariance (finiteTurnReference p x).operator 0 (finiteTurnReferenceCovariance p x)

theorem originalFiniteTurnReferenceMoments_checked : OriginalFiniteTurnReferenceMoments := @Mukanov.Bosonic.finite_turn_reference_moments

def OriginalFiniteTurnReferenceCovariancePositive : Prop :=
  ∀ (p : FiniteTurnParameters) (x : FiniteTurnScale),
    (finiteTurnReferenceCovariance p x).PosDef

theorem originalFiniteTurnReferenceCovariancePositive_checked : OriginalFiniteTurnReferenceCovariancePositive := @Mukanov.Bosonic.finite_turn_reference_covariance_positive

def OriginalFiniteTurnReferenceInitialVacuum : Prop :=
  ∀ (p : FiniteTurnParameters),
    ofDensity (finiteTurnReference p finiteTurnInitial)=ofDensity jointNumberVacuum

theorem originalFiniteTurnReferenceInitialVacuum_checked : OriginalFiniteTurnReferenceInitialVacuum := @Mukanov.Bosonic.finite_turn_reference_initial_vacuum

def OriginalFiniteTurnSameReferenceTransport : Prop :=
  ∀ (p : FiniteTurnParameters) (x t : FiniteTurnScale),
    twoModePush (finiteTurnPropagator p x t) (ofDensity (finiteTurnReference p t))=
      ofDensity (finiteTurnReference p x)

theorem originalFiniteTurnSameReferenceTransport_checked : OriginalFiniteTurnSameReferenceTransport := @Mukanov.Bosonic.finite_turn_same_reference_transport

def OriginalFiniteTurnReferenceFromOriginalVacuum : Prop :=
  ∀ (p : FiniteTurnParameters) (x : FiniteTurnScale),
    twoModePush (finiteTurnPropagator p x finiteTurnInitial) (ofDensity jointNumberVacuum)=
      ofDensity (finiteTurnReference p x)

theorem originalFiniteTurnReferenceFromOriginalVacuum_checked : OriginalFiniteTurnReferenceFromOriginalVacuum := @Mukanov.Bosonic.finite_turn_reference_from_original_vacuum

def OriginalFiniteTurnRetainedEntropyEnergy : Prop :=
  ∀ (p : FiniteTurnParameters),
    HasFiniteOneModeEnergy (finiteTurnRetainedEntropy p).operator

theorem originalFiniteTurnRetainedEntropyEnergy_checked : OriginalFiniteTurnRetainedEntropyEnergy := @Mukanov.Bosonic.finite_turn_retained_entropy_energy

def OriginalFiniteTurnCurvaturePurity : Prop :=
  ∀ (p : FiniteTurnParameters) (x : FiniteTurnScale),
    let rho := partialTraceDensity (finiteTurnReference p x)
    IsFockTraceClass (rho.operator*rho.operator) ∧
      fockTrace (rho.operator*rho.operator)=
        ((1/(2*Real.sqrt (Matrix.det (block11 (finiteTurnReferenceCovariance p x)))):ℝ):ℂ)

theorem originalFiniteTurnCurvaturePurity_checked : OriginalFiniteTurnCurvaturePurity := @Mukanov.Bosonic.finite_turn_curvature_purity

def OriginalFiniteTurnRetainedEntropyPurity : Prop :=
  ∀ (p : FiniteTurnParameters),
    IsFockTraceClass ((finiteTurnRetainedEntropy p).operator*(finiteTurnRetainedEntropy p).operator) ∧
      fockTrace ((finiteTurnRetainedEntropy p).operator*(finiteTurnRetainedEntropy p).operator)=
        ((1/(2*Real.sqrt (Matrix.det (block22
          (finiteTurnReferenceCovariance p finiteTurnReplacement)))):ℝ):ℂ)

theorem originalFiniteTurnRetainedEntropyPurity_checked : OriginalFiniteTurnRetainedEntropyPurity := @Mukanov.Bosonic.finite_turn_retained_entropy_purity

def OriginalScalarPhaseImplementsIdentity : Prop :=
  ∀ (t : ℝ),
    ImplementsJoint (scalarPhaseUnitary t) (1 : JointPhaseMatrix)

theorem originalScalarPhaseImplementsIdentity_checked : OriginalScalarPhaseImplementsIdentity := @Mukanov.Bosonic.scalar_phase_implements_identity

def OriginalScalarPhaseSameTraceAction : Prop :=
  ∀ (t : ℝ) (T : FockTraceClass (ℕ × ℕ)),
    twoModePush (scalarPhaseUnitary t) T=T

theorem originalScalarPhaseSameTraceAction_checked : OriginalScalarPhaseSameTraceAction := @Mukanov.Bosonic.scalar_phase_same_trace_action

def OriginalScalarPhaseVectorDerivative : Prop :=
  ∀ (x : FockSpace (ℕ × ℕ)) (t : ℝ),
    HasDerivAt (fun s => scalarPhaseUnitary s x)
      ((-Complex.I) • scalarPhaseUnitary t x) t

theorem originalScalarPhaseVectorDerivative_checked : OriginalScalarPhaseVectorDerivative := @Mukanov.Bosonic.scalar_phase_vector_derivative

def OriginalScalarPhaseStronglyContinuous : Prop :=
  ∀ (x : FockSpace (ℕ × ℕ)),
    Continuous (fun t => scalarPhaseUnitary t x)

theorem originalScalarPhaseStronglyContinuous_checked : OriginalScalarPhaseStronglyContinuous := @Mukanov.Bosonic.scalar_phase_strongly_continuous

def OriginalScalarPhaseSchrodingerIdentity : Prop :=
  ∀ (x : FockSpace (ℕ × ℕ)) (t : ℝ),
    Complex.I • deriv (fun s => scalarPhaseUnitary s x) t=scalarPhaseUnitary t x

theorem originalScalarPhaseSchrodingerIdentity_checked : OriginalScalarPhaseSchrodingerIdentity := @Mukanov.Bosonic.scalar_phase_schrodinger_identity

end Mukanov.PaperOperationalSpecV44

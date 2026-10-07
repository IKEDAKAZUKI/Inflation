import Mukanov.Symplectic.FiniteFactorization
import Mukanov.Bosonic.SymplecticTwoMode
import Mukanov.Symplectic.Williamson
import Mukanov.Bosonic.ActualWilliamson
import Mukanov.Bosonic.ActualLogNegativity
import Mukanov.Bosonic.ActualGaussianPurity
import Mukanov.Symplectic.SpectrumInvariants
import Mukanov.Bosonic.GaussianPhysicalSpectrum
import Mukanov.Bosonic.WilliamsonRegression
import Mukanov.Bosonic.TwoModeGaussianStates
import Mukanov.Bosonic.TwoModeUnitaryTransport

/-! Independently stated original-source propositions. The definitions spell out
all quantified inputs and conclusions. Their checked theorems invoke the
constructive proofs. No statement is replaced by a type alias or assumed goal. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mukanov.PaperSpecV43
open Mukanov.Bosonic Mukanov.Bosonic.FockTraceClass Mukanov.Sp4
open MeasureTheory Set Filter Topology InnerProductSpace
open scoped ComplexOrder Matrix.Norms.L2Operator

def OriginalFiniteSymplecticWord : Prop :=
  ∀ (S : Mukanov.Sp4.Phase) (hS : IsPaperSymplectic S),
    ∃ (t : ℝ) (A P Q : Mukanov.Sp4.Block),
      (t=0 ∨ t=1 ∨ t = -1) ∧ Matrix.det A ≠ 0 ∧ P.transpose=P ∧ Q.transpose=Q ∧
      S=lower P*linearLift A*upper Q*lower (-t • (1 : Mukanov.Sp4.Block))

theorem originalFiniteSymplecticWord_checked : OriginalFiniteSymplecticWord := @Mukanov.Sp4.original_finite_factorization

def OriginalArbitrarySp4Implementation : Prop :=
  ∀ (S : JointPhaseMatrix)
    (hS : S*omega4*S.transpose=omega4),
    ∃ U : JointFockUnitary, ImplementsJoint U S

theorem originalArbitrarySp4Implementation_checked : OriginalArbitrarySp4Implementation := @Mukanov.Bosonic.exists_original_two_mode_implementer

def OriginalArbitrarySp4Weyl : Prop :=
  ∀ (S : JointPhaseMatrix) (hS : S*omega4*S.transpose=omega4)
    (a : JointQuadratureDirection) (x : FockSpace (ℕ × ℕ)),
    jointWeyl a (symplecticTwoUnitary S hS x)=
      symplecticTwoUnitary S hS (jointWeyl (jointWeylPullback S a) x)

theorem originalArbitrarySp4Weyl_checked : OriginalArbitrarySp4Weyl := @Mukanov.Bosonic.original_two_mode_weyl

def OriginalPositiveWilliamson : Prop :=
  ∀ (V : Mukanov.Sp4.Phase) (hV : V.PosDef),
    ∃ (nu mu : ℝ) (S : Mukanov.Sp4.Phase), 0 < nu ∧ 0 < mu ∧
      S*omega4*S.transpose=omega4 ∧ S*pairedDiagonal nu mu*S.transpose=V

theorem originalPositiveWilliamson_checked : OriginalPositiveWilliamson := @Mukanov.Sp4.original_two_mode_williamson

def OriginalSameTraceClassWilliamson : Prop :=
  ∀ (T : FockTraceClass (ℕ × ℕ))
    (V : JointPhaseMatrix) (hV : V.PosDef)
    (hT : ∀ a : JointQuadratureDirection, boundedPairing (jointWeyl a) T=
      Complex.exp ((-jointQuadraticForm V a/2 : ℝ):ℂ)),
    ∃ (nu mu : ℝ) (S : JointPhaseMatrix) (U : JointFockUnitary),
      0 < nu ∧ 0 < mu ∧ S*omega4*S.transpose=omega4 ∧
      S*pairedDiagonal nu mu*S.transpose=V ∧ ImplementsJoint U S ∧
      (twoModePush U.symm T).val=signedGaussianPair nu mu ∧
      Real.log ‖T‖=max 0 (-Real.log (2*nu))+max 0 (-Real.log (2*mu))

theorem originalSameTraceClassWilliamson_checked : OriginalSameTraceClassWilliamson := @Mukanov.Bosonic.actual_trace_class_williamson

def OriginalSourcePTWilliamson : Prop :=
  ∀ (C : FockChannel ℕ ℕ) (Phi : GaussianChannel1)
    (hC : ActualGaussianWeylLaw C Phi.X Phi.Y) (hCP : Phi.Physical)
    (n : ℝ) (hn : 0 < n),
    ∃ (nu mu : ℝ) (S : JointPhaseMatrix) (U : JointFockUnitary),
      0 < nu ∧ 0 < mu ∧ S*omega4*S.transpose=omega4 ∧
      S*pairedDiagonal nu mu*S.transpose=
        referencePTCovariance (tmsvOutputCovariance Phi.toOneModeGaussianData n) ∧
      ImplementsJoint U S ∧
      (twoModePush U.symm (C.sourceTMSVOutputPT n hn)).val=signedGaussianPair nu mu ∧
      Real.log ‖C.sourceTMSVOutputPT n hn‖=
        max 0 (-Real.log (2*nu))+max 0 (-Real.log (2*mu))

theorem originalSourcePTWilliamson_checked : OriginalSourcePTWilliamson := @Mukanov.Bosonic.original_source_pt_williamson

def OriginalSourceLogNegativity : Prop :=
  ∀ (C : FockChannel ℕ ℕ) (Phi : GaussianChannel1)
    (hC : ActualGaussianWeylLaw C Phi.X Phi.Y) (hCP : Phi.Physical)
    (n : ℝ) (hn : 0 < n),
    Real.log ‖C.sourceTMSVOutputPT n hn‖=
      max 0 (-Real.log (2*smallestSymplecticFrequency
        (referencePTCovariance (tmsvOutputCovariance Phi.toOneModeGaussianData n))))

theorem originalSourceLogNegativity_checked : OriginalSourceLogNegativity := @Mukanov.Bosonic.actual_gaussian_source_log_negativity

def OriginalExplicitInvariantLogNegativity : Prop :=
  ∀ (C : FockChannel ℕ ℕ) (Phi : GaussianChannel1)
    (hC : ActualGaussianWeylLaw C Phi.X Phi.Y) (hCP : Phi.Physical)
    (n : ℝ) (hn : 0 < n),
    let V := referencePTCovariance (tmsvOutputCovariance Phi.toOneModeGaussianData n)
    Real.log ‖C.sourceTMSVOutputPT n hn‖=
      max 0 (-Real.log (2*Real.sqrt ((symplecticDelta V-
        Real.sqrt ((symplecticDelta V)^2-4*Matrix.det V))/2)))

theorem originalExplicitInvariantLogNegativity_checked : OriginalExplicitInvariantLogNegativity := @Mukanov.Bosonic.actual_gaussian_source_log_negativity_formula

def OriginalHamiltonianLogNegativity : Prop :=
  ∀ (C : FockChannel ℕ ℕ) (Phi : GaussianChannel1)
    (hC : ActualGaussianWeylLaw C Phi.X Phi.Y) (hCP : Phi.Physical)
    (h : Mat2) (hh : h.PosDef) (n : ℝ) (hn : 0 < n),
    Real.log ‖(hamiltonianInputChannel C h hh).sourceTMSVOutputPT n hn‖=
      max 0 (-Real.log (2*smallestSymplecticFrequency
        (referencePTCovariance (tmsvOutputCovariance
          (hamiltonianInputGaussianData Phi h).toOneModeGaussianData n))))

theorem originalHamiltonianLogNegativity_checked : OriginalHamiltonianLogNegativity := @Mukanov.Bosonic.actual_hamiltonian_source_log_negativity

def OriginalDensityPurity : Prop :=
  ∀ (rho : FockDensity (ℕ × ℕ))
    (V : JointPhaseMatrix) (hV : V.PosDef)
    (hW : ∀ a : JointQuadratureDirection, densityWeylCharacteristic rho a=
      Complex.exp ((-jointQuadraticForm V a/2 : ℝ):ℂ)),
    IsFockTraceClass (rho.operator*rho.operator) ∧
      fockTrace (rho.operator*rho.operator)=((1/(4*Real.sqrt (Matrix.det V)):ℝ):ℂ)

theorem originalDensityPurity_checked : OriginalDensityPurity := @Mukanov.Bosonic.actual_gaussian_density_purity

def OriginalSourcePurity : Prop :=
  ∀ (C : FockChannel ℕ ℕ) (Phi : GaussianChannel1)
    (hC : ActualGaussianWeylLaw C Phi.X Phi.Y) (hCP : Phi.Physical)
    (n : ℝ) (hn : 0 < n),
    IsFockTraceClass ((C.sourceTMSVOutput n hn).val*(C.sourceTMSVOutput n hn).val) ∧
      fockTrace ((C.sourceTMSVOutput n hn).val*(C.sourceTMSVOutput n hn).val)=
        ((1/(4*Real.sqrt (Matrix.det (tmsvOutputCovariance Phi.toOneModeGaussianData n))):ℝ):ℂ)

theorem originalSourcePurity_checked : OriginalSourcePurity := @Mukanov.Bosonic.actual_gaussian_source_purity

def OriginalPositiveSymplecticRoots : Prop :=
  ∀ (V : Mukanov.Sp4.Phase) (hV : V.PosDef),
    0 < smallestSymplecticFrequency V ∧
      smallestSymplecticFrequency V ≤ largestSymplecticFrequency V ∧
      0 ≤ (symplecticDelta V)^2-4*Matrix.det V

theorem originalPositiveSymplecticRoots_checked : OriginalPositiveSymplecticRoots := @Mukanov.Sp4.original_positive_symplectic_frequencies

def OriginalPhysicalCovarianceDeterminant : Prop :=
  ∀ (rho : FockDensity (ℕ × ℕ)) (V : JointPhaseMatrix) (hV : V.PosDef)
    (hW : ∀ a : JointQuadratureDirection, densityWeylCharacteristic rho a=
      Complex.exp ((-jointQuadraticForm V a/2 : ℝ):ℂ)),
    1/2 ≤ smallestSymplecticFrequency V ∧ (1/16 : ℝ) ≤ Matrix.det V

theorem originalPhysicalCovarianceDeterminant_checked : OriginalPhysicalCovarianceDeterminant := @Mukanov.Bosonic.actual_gaussian_density_symplectic_lower_bound

def OriginalIdentityChannel : Prop :=
  ∀ (T : FockTraceClass (ℕ × ℕ)),
    twoModePush (symplecticTwoUnitary 1 identity_symplectic_matrix) T=T

theorem originalIdentityChannel_checked : OriginalIdentityChannel := @Mukanov.Bosonic.original_identity_unitary_action

def OriginalRepeatedSymplecticRoots : Prop :=
  ∀ (nu : ℝ) (hn : 0 < nu),
    smallestSymplecticFrequency (pairedDiagonal nu nu)=nu ∧
      largestSymplecticFrequency (pairedDiagonal nu nu)=nu ∧
      (symplecticDelta (pairedDiagonal nu nu))^2-4*Matrix.det (pairedDiagonal nu nu)=0

theorem originalRepeatedSymplecticRoots_checked : OriginalRepeatedSymplecticRoots := @Mukanov.Bosonic.repeated_original_symplectic_frequency

def OriginalVacuumEdge : Prop :=
  smallestSymplecticFrequency (pairedDiagonal (1/2) (1/2))=1/2 ∧
      largestSymplecticFrequency (pairedDiagonal (1/2) (1/2))=1/2 ∧
      (symplecticDelta (pairedDiagonal (1/2) (1/2)))^2-
        4*Matrix.det (pairedDiagonal (1/2) (1/2))=0

theorem originalVacuumEdge_checked : OriginalVacuumEdge := @Mukanov.Bosonic.vacuum_edge_original_frequency

def OriginalSingularNoiseQuantitative : Prop :=
  ∀ (r : ℝ) (n : ℝ) (hn : 0 < n),
    Real.log ‖(singularNoiseChannel r).sourceTMSVOutputPT n hn‖=
      max 0 (-Real.log (2*smallestSymplecticFrequency
        (referencePTCovariance (tmsvOutputCovariance (singularNoiseGaussianData r).toOneModeGaussianData n))))

theorem originalSingularNoiseQuantitative_checked : OriginalSingularNoiseQuantitative := @Mukanov.Bosonic.original_singular_noise_quantitative_regression

def OriginalActualReferenceMoments : Prop :=
  ∀ (S : JointPhaseMatrix) (hS : S*omega4*S.transpose=omega4),
    HasFiniteFockEnergy (symplecticReferenceDensity S hS).operator ∧
      HasFockCovariance (symplecticReferenceDensity S hS).operator 0 (symplecticVacuumCovariance S)

theorem originalActualReferenceMoments_checked : OriginalActualReferenceMoments := @Mukanov.Bosonic.symplectic_reference_moments

def OriginalPointwisePhaseIndependentAction : Prop :=
  ∀ (U V : JointFockUnitary) (S : JointPhaseMatrix)
    (hU : ImplementsJoint U S) (hV : ImplementsJoint V S) (T : FockTraceClass (ℕ × ℕ)),
    twoModePush U T=twoModePush V T

theorem originalPointwisePhaseIndependentAction_checked : OriginalPointwisePhaseIndependentAction := @Mukanov.Bosonic.same_symplectic_implementer_action

def OriginalSignedPairPositive : Prop :=
  ∀ (nu mu : ℝ) (hn : 0 < nu) (hm : 0 < mu),
    0 ≤ signedGaussianPair nu mu ↔ 1/2 ≤ nu ∧ 1/2 ≤ mu

theorem originalSignedPairPositive_checked : OriginalSignedPairPositive := @Mukanov.Bosonic.signed_gaussian_pair_positive_iff

end Mukanov.PaperSpecV43

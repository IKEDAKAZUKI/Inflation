import Mukanov.Analysis.L1InitialValue
import Mukanov.FiniteTurn.InitialData
import Mukanov.Bosonic.TwoTimeFrame
import Mukanov.Bosonic.ActualMarginalPurity

/-! The original finite-turn initial surface x_i=250 constructs its fundamental
matrix, actual reference density, and exact two-time Hilbert action. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mukanov.Bosonic
open FockTraceClass MeasureTheory Set Filter Topology
open scoped Matrix.Norms.L2Operator

abbrev FiniteTurnScale := {x : ℝ // 0<x}

def finiteTurnInitial : FiniteTurnScale := ⟨250,by norm_num⟩
def finiteTurnReplacement : FiniteTurnScale := ⟨20,by norm_num⟩

theorem finite_turn_ae_hamiltonian (p : FiniteTurnParameters) :
    ∀ᵐ x,0<x → (finiteTurnRawGenerator p x).transpose*omega4+
      omega4*finiteTurnRawGenerator p x=0 :=
  Filter.Eventually.of_forall (fun x _ => finiteTurnRawGenerator_hamiltonian p x)

def finiteTurnFundamental (p : FiniteTurnParameters) : ℝ → Mat4 :=
  hamiltonianIVP (finiteTurnRawGenerator p) 250 (by norm_num)
    (finiteTurnRawGenerator_locally_integrable p) (finite_turn_ae_hamiltonian p)

theorem finite_turn_initial_value (p : FiniteTurnParameters) :
    finiteTurnFundamental p 250=1 ∧ LocallyACMatrixOnIoi (finiteTurnFundamental p) 0 ∧
      (∀ᵐ x,0<x → HasDerivAt (finiteTurnFundamental p)
        (finiteTurnRawGenerator p x*finiteTurnFundamental p x) x) ∧
      (∀ x>0,IsPaperSymplectic (finiteTurnFundamental p x)) ∧
      (∀ F : ℝ → Mat4, F 250=1 → LocallyACMatrixOnIoi F 0 →
        (∀ᵐ x,0<x → HasDerivAt F (finiteTurnRawGenerator p x*F x) x) →
        ∀ x>0,F x=finiteTurnFundamental p x) :=
  hamiltonianIVP_spec (finiteTurnRawGenerator p) 250 (by norm_num)
    (finiteTurnRawGenerator_locally_integrable p) (finite_turn_ae_hamiltonian p)

theorem finite_turn_fundamental_symplectic (p : FiniteTurnParameters) (x : FiniteTurnScale) :
    IsPaperSymplectic (finiteTurnFundamental p x.val) :=
  (finite_turn_initial_value p).2.2.2.1 x.val x.property

def finiteTurnFrame (p : FiniteTurnParameters) (x : FiniteTurnScale) : JointFockUnitary :=
  symplecticTwoUnitary (finiteTurnFundamental p x.val) (finite_turn_fundamental_symplectic p x)

theorem finite_turn_frame_implements (p : FiniteTurnParameters) (x : FiniteTurnScale) :
    ImplementsJoint (finiteTurnFrame p x) (finiteTurnFundamental p x.val) :=
  symplectic_two_implements _ _

def finiteTurnPropagator (p : FiniteTurnParameters) (x t : FiniteTurnScale) : JointFockUnitary :=
  frameTwoTime (finiteTurnFrame p) x t

theorem finite_turn_propagator_implements (p : FiniteTurnParameters) (x t : FiniteTurnScale) :
    ImplementsJoint (finiteTurnPropagator p x t) (fundamentalFlow (finiteTurnFundamental p) x.val t.val) :=
  frame_two_time_implements (fun y : FiniteTurnScale => finiteTurnFundamental p y.val)
    (finite_turn_fundamental_symplectic p) (finiteTurnFrame p) (finite_turn_frame_implements p) x t

theorem finite_turn_propagator_identity (p : FiniteTurnParameters) (x : FiniteTurnScale) :
    finiteTurnPropagator p x x=LinearIsometryEquiv.refl ℂ _ := frame_two_time_diagonal _ _

theorem finite_turn_propagator_composition (p : FiniteTurnParameters) (x t u : FiniteTurnScale) :
    (finiteTurnPropagator p t u).trans (finiteTurnPropagator p x t)=finiteTurnPropagator p x u :=
  frame_two_time_comp _ _ _ _

theorem finite_turn_flow_composition (p : FiniteTurnParameters) (x t u : FiniteTurnScale) :
    fundamentalFlow (finiteTurnFundamental p) x.val t.val*
      fundamentalFlow (finiteTurnFundamental p) t.val u.val=
        fundamentalFlow (finiteTurnFundamental p) x.val u.val := by
  unfold fundamentalFlow
  calc
    _ = finiteTurnFundamental p x.val*((finiteTurnFundamental p t.val)⁻¹*
      finiteTurnFundamental p t.val)*(finiteTurnFundamental p u.val)⁻¹ := by noncomm_ring
    _ = _ := by rw [paperSymplectic_inv_mul (finite_turn_fundamental_symplectic p t)]; simp

def finiteTurnReference (p : FiniteTurnParameters) (x : FiniteTurnScale) : FockDensity (ℕ × ℕ) :=
  gaussianReferenceDensity (finiteTurnFrame p x)

def finiteTurnReferenceCovariance (p : FiniteTurnParameters) (x : FiniteTurnScale) : JointPhaseMatrix :=
  symplecticVacuumCovariance (finiteTurnFundamental p x.val)

theorem finite_turn_reference_characteristic (p : FiniteTurnParameters) (x : FiniteTurnScale)
    (a : JointQuadratureDirection) :
    densityWeylCharacteristic (finiteTurnReference p x) a=
      Complex.exp ((-jointQuadraticForm (finiteTurnReferenceCovariance p x) a/2 : ℝ):ℂ) :=
  implemented_reference_characteristic _ _ (finite_turn_frame_implements p x) a

theorem finite_turn_reference_moments (p : FiniteTurnParameters) (x : FiniteTurnScale) :
    HasFiniteFockEnergy (finiteTurnReference p x).operator ∧
      HasFockCovariance (finiteTurnReference p x).operator 0 (finiteTurnReferenceCovariance p x) :=
  implemented_reference_moments _ _ (finite_turn_frame_implements p x)

theorem finite_turn_reference_covariance_positive (p : FiniteTurnParameters) (x : FiniteTurnScale) :
    (finiteTurnReferenceCovariance p x).PosDef :=
  mixed_fock_covariance_posDef _ (finite_turn_reference_moments p x).1
    (finite_turn_reference_moments p x).2

/-- The original x_i=250 density is exactly the joint number vacuum. -/
theorem finite_turn_reference_initial_vacuum (p : FiniteTurnParameters) :
    ofDensity (finiteTurnReference p finiteTurnInitial)=ofDensity jointNumberVacuum := by
  apply directional_characteristic_injective
  intro a
  change densityWeylCharacteristic (finiteTurnReference p finiteTurnInitial) a=
    densityWeylCharacteristic jointNumberVacuum a
  rw [finite_turn_reference_characteristic,joint_number_vacuum_characteristic]
  have hv : finiteTurnReferenceCovariance p finiteTurnInitial=(1/2 : ℝ) • (1 : Mat4) := by
    change symplecticVacuumCovariance (finiteTurnFundamental p 250)=_
    rw [(finite_turn_initial_value p).1]
    simp [symplecticVacuumCovariance]
  rw [hv]

theorem finite_turn_same_reference_transport (p : FiniteTurnParameters) (x t : FiniteTurnScale) :
    twoModePush (finiteTurnPropagator p x t) (ofDensity (finiteTurnReference p t))=
      ofDensity (finiteTurnReference p x) := frame_reference_transport _ _ _

/-- Same uninterrupted reference, starting with the original vacuum at 250. -/
theorem finite_turn_reference_from_original_vacuum (p : FiniteTurnParameters) (x : FiniteTurnScale) :
    twoModePush (finiteTurnPropagator p x finiteTurnInitial) (ofDensity jointNumberVacuum)=
      ofDensity (finiteTurnReference p x) := by
  rw [← finite_turn_reference_initial_vacuum p]
  exact finite_turn_same_reference_transport p x finiteTurnInitial

def finiteTurnRetainedEntropy (p : FiniteTurnParameters) : FockDensity ℕ :=
  retainedEnvironmentDensity (finiteTurnReference p finiteTurnReplacement)

theorem finite_turn_retained_entropy_energy (p : FiniteTurnParameters) :
    HasFiniteOneModeEnergy (finiteTurnRetainedEntropy p).operator :=
  retained_environment_finite_energy _ (finite_turn_reference_moments p finiteTurnReplacement).1

/-- Actual one-mode trace purity of the uninterrupted original curvature reference. -/
theorem finite_turn_curvature_purity (p : FiniteTurnParameters) (x : FiniteTurnScale) :
    let rho := partialTraceDensity (finiteTurnReference p x)
    IsFockTraceClass (rho.operator*rho.operator) ∧
      fockTrace (rho.operator*rho.operator)=
        ((1/(2*Real.sqrt (Matrix.det (block11 (finiteTurnReferenceCovariance p x)))):ℝ):ℂ) :=
  actual_reference_curvature_purity _ _ (finite_turn_reference_covariance_positive p x)
    (finite_turn_reference_characteristic p x)

theorem finite_turn_retained_entropy_purity (p : FiniteTurnParameters) :
    IsFockTraceClass ((finiteTurnRetainedEntropy p).operator*(finiteTurnRetainedEntropy p).operator) ∧
      fockTrace ((finiteTurnRetainedEntropy p).operator*(finiteTurnRetainedEntropy p).operator)=
        ((1/(2*Real.sqrt (Matrix.det (block22
          (finiteTurnReferenceCovariance p finiteTurnReplacement)))):ℝ):ℂ) :=
  actual_reference_entropy_purity _ _ (finite_turn_reference_covariance_positive p finiteTurnReplacement)
    (finite_turn_reference_characteristic p finiteTurnReplacement)

/-- All finite e-folds map into the same positive-x domain. -/
def finiteTurnAtEfold (p : FiniteTurnParameters) (N : ℝ) : FiniteTurnScale :=
  ⟨finiteX p.epsilon N,finiteX_pos p.epsilon_lt_one⟩

end Mukanov.Bosonic

import Mukanov.Bosonic.TwoModeUnitaryTransport
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! A time-dependent scalar phase preserves every Weyl and trace-class action
while contributing a scalar Schrödinger generator. This regression separates
pointwise implementers from a phase-fixed quadratic Hamiltonian evolution. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace Mukanov.Bosonic
open FockTraceClass

def scalarPhaseUnitary (t : ℝ) : JointFockUnitary where
  toFun x := Complex.exp (-(t:ℂ)*Complex.I) • x
  invFun x := Complex.exp ((t:ℂ)*Complex.I) • x
  left_inv x := by
    simp only [smul_smul,← Complex.exp_add,neg_mul,add_neg_cancel,Complex.exp_zero,one_smul]
  right_inv x := by
    simp only [smul_smul,← Complex.exp_add,neg_mul,neg_add_cancel,Complex.exp_zero,one_smul]
  map_add' x y := smul_add _ _ _
  map_smul' c x := by simp only [smul_smul,RingHom.id_apply,mul_comm]
  norm_map' x := by simp [norm_smul,Complex.norm_exp]

theorem scalar_phase_implements_identity (t : ℝ) :
    ImplementsJoint (scalarPhaseUnitary t) (1 : JointPhaseMatrix) := by
  intro (a : JointQuadratureDirection) (x : FockSpace (ℕ × ℕ))
  rw [joint_pullback_one]
  change (jointWeyl a) (Complex.exp (-(t:ℂ)*Complex.I) • x)=
    Complex.exp (-(t:ℂ)*Complex.I) • (jointWeyl a) x
  exact (jointWeyl a).map_smul (Complex.exp (-(t:ℂ)*Complex.I)) x

theorem scalar_phase_same_trace_action (t : ℝ) (T : FockTraceClass (ℕ × ℕ)) :
    twoModePush (scalarPhaseUnitary t) T=T := by
  rw [same_symplectic_implementer_action _ (LinearIsometryEquiv.refl ℂ _) 1
    (scalar_phase_implements_identity t) implements_joint_identity T,two_mode_push_identity]

/-- Every vector has a differentiable phase orbit with its actual scalar generator. -/
theorem scalar_phase_vector_derivative (x : FockSpace (ℕ × ℕ)) (t : ℝ) :
    HasDerivAt (fun s => scalarPhaseUnitary s x)
      ((-Complex.I) • scalarPhaseUnitary t x) t := by
  have hr : HasDerivAt (fun s : ℝ => (s:ℂ)) 1 t :=
    Complex.ofRealCLM.hasFDerivAt.hasDerivAt
  have h := (((hr.neg).mul_const Complex.I).cexp).smul_const x
  convert! h using 1
  change (-Complex.I) • (Complex.exp (-(t:ℂ)*Complex.I) • x)=
    (Complex.exp (-(t:ℂ)*Complex.I)*(-1*Complex.I)) • x
  rw [smul_smul]
  congr 1
  ring

theorem scalar_phase_strongly_continuous (x : FockSpace (ℕ × ℕ)) :
    Continuous (fun t => scalarPhaseUnitary t x) :=
  continuous_iff_continuousAt.mpr (fun t => (scalar_phase_vector_derivative x t).continuousAt)

/-- Identical canonical motion can accompany a nonzero scalar Schrödinger generator. -/
theorem scalar_phase_schrodinger_identity (x : FockSpace (ℕ × ℕ)) (t : ℝ) :
    Complex.I • deriv (fun s => scalarPhaseUnitary s x) t=scalarPhaseUnitary t x := by
  rw [(scalar_phase_vector_derivative x t).deriv,smul_smul]
  simp [Complex.I_sq]

end Mukanov.Bosonic

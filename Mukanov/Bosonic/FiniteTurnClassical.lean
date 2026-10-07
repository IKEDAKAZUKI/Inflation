import Mukanov.Bosonic.FiniteTurnDynamics
import Mukanov.Analysis.ContinuousInitialValue

/-! Classical time differentiation of the SAME original finite-turn solution.
The decreasing x(N) map fixes the sign of the e-fold Hamiltonian exactly. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mukanov.Bosonic
open MeasureTheory Set Filter Topology
open scoped Matrix.Norms.L2Operator

theorem finite_turn_everywhere_ode (p : FiniteTurnParameters) {x : ℝ} (hx : 0<x) :
    HasDerivAt (finiteTurnFundamental p)
      (finiteTurnRawGenerator p x*finiteTurnFundamental p x) x :=
  hamiltonianIVP_classical (finiteTurnRawGenerator p) 250 (by norm_num)
    (finiteTurnRawGenerator_locally_integrable p) (finite_turn_ae_hamiltonian p)
    (finiteTurnRawGenerator_continuousOn p) hx

def finiteTurnNGenerator (p : FiniteTurnParameters) (N : ℝ) : Mat4 :=
  omega4*finiteTurnNHamiltonian ((1-p.epsilon)*finiteX p.epsilon N)
    (finiteTurnProfile p.r0 p.Non p.Noff p.width N)
    (p.massRatio^2+(finiteTurnProfile p.r0 p.Non p.Noff p.width N)^2)

def finiteTurnNFundamental (p : FiniteTurnParameters) (N : ℝ) : Mat4 :=
  finiteTurnFundamental p (finiteX p.epsilon N)

/-- Exact sign and coefficient correspondence with the manuscript x equation. -/
theorem finite_turn_original_N_generator (p : FiniteTurnParameters) (N : ℝ) :
    (-(1-p.epsilon)*finiteX p.epsilon N) • finiteTurnRawGenerator p (finiteX p.epsilon N)=
      finiteTurnNGenerator p N := by
  have ha : (1-p.epsilon)*finiteX p.epsilon N ≠ 0 :=
    (mul_pos (sub_pos.mpr p.epsilon_lt_one) (finiteX_pos p.epsilon_lt_one)).ne'
  have h := finite_turn_time_generator ((1-p.epsilon)*finiteX p.epsilon N)
    (finiteTurnProfile p.r0 p.Non p.Noff p.width N)
    (p.massRatio^2+(finiteTurnProfile p.r0 p.Non p.Noff p.width N)^2) ha
  simpa only [finiteTurnRawGenerator,finiteTurnRawHamiltonian,finiteTurnGenerator,
    finiteTurnC,finiteTurnAtScale,finiteN_finiteX p.epsilon_lt_one,finiteTurnNGenerator,neg_mul] using h

/-- The original finite-turn fundamental matrix obeys its e-fold ODE everywhere. -/
theorem finite_turn_original_N_ode (p : FiniteTurnParameters) (N : ℝ) :
    HasDerivAt (finiteTurnNFundamental p)
      (finiteTurnNGenerator p N*finiteTurnNFundamental p N) N := by
  have h := (finite_turn_everywhere_ode p (x := finiteX p.epsilon N) (finiteX_pos p.epsilon_lt_one)).scomp N
    (finiteX_hasDerivAt p.epsilon_lt_one N)
  have he : (-(1-p.epsilon)*finiteX p.epsilon N) •
      (finiteTurnRawGenerator p (finiteX p.epsilon N)*finiteTurnFundamental p (finiteX p.epsilon N))=
        finiteTurnNGenerator p N*finiteTurnNFundamental p N := by
    rw [← Matrix.smul_mul,finite_turn_original_N_generator]
    rfl
  rw [he] at h
  exact h

theorem finite_turn_original_N_initial (p : FiniteTurnParameters) :
    finiteTurnNFundamental p (finiteN p.epsilon 250)=1 := by
  rw [finiteTurnNFundamental,finiteX_finiteN p.epsilon_lt_one (by norm_num)]
  exact (finite_turn_initial_value p).1

/-- The same uninterrupted reference covariance obeys its actual Lyapunov equation. -/
theorem finite_turn_reference_covariance_derivative (p : FiniteTurnParameters) (N : ℝ) :
    HasDerivAt (fun t => symplecticVacuumCovariance (finiteTurnNFundamental p t))
      (finiteTurnNGenerator p N*symplecticVacuumCovariance (finiteTurnNFundamental p N)+
        symplecticVacuumCovariance (finiteTurnNFundamental p N)*(finiteTurnNGenerator p N).transpose) N := by
  have hd := finite_turn_original_N_ode p N
  have ht : HasDerivAt (fun t => (finiteTurnNFundamental p t).transpose)
      (finiteTurnNGenerator p N*finiteTurnNFundamental p N).transpose N := by
    simpa only [Function.comp_def,transpose4CLM_apply] using
      transpose4CLM.hasFDerivAt.comp_hasDerivAt N hd
  have h := (hd.mul ht).const_smul (1/2 : ℝ)
  convert! h using 1 <;>
    simp only [symplecticVacuumCovariance,Matrix.transpose_mul,Matrix.smul_mul,
      Matrix.mul_smul,mul_assoc,smul_add]

end Mukanov.Bosonic

import Mukanov.FiniteTurn.Model
import Mukanov.Analysis.L1Hamiltonian

/-! Original finite-turn profile and finite-surface coordinates. The x-equation
keeps the manuscript Hamiltonian sign. No persistent resonant tail is imposed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mukanov
open MeasureTheory Set Filter Topology
open scoped Matrix.Norms.L2Operator

/-- Physical parameters only. Fundamental matrices and quantum outputs are constructed later. -/
structure FiniteTurnParameters where
  epsilon : ℝ
  epsilon_nonneg : 0 ≤ epsilon
  epsilon_lt_one : epsilon < 1
  r0 : ℝ
  Non : ℝ
  Noff : ℝ
  width : ℝ
  width_pos : 0 < width
  massRatio : ℝ

def finiteN (epsilon x : ℝ) : ℝ := -Real.log ((1-epsilon)*x)/(1-epsilon)

theorem finiteN_finiteX {epsilon : ℝ} (he : epsilon<1) (N : ℝ) :
    finiteN epsilon (finiteX epsilon N)=N := by
  have hd : 1-epsilon ≠ 0 := (sub_pos.mpr he).ne'
  unfold finiteN finiteX
  rw [mul_div_cancel₀ _ hd,Real.log_exp]
  field_simp <;> ring

theorem finiteX_finiteN {epsilon x : ℝ} (he : epsilon<1) (hx : 0<x) :
    finiteX epsilon (finiteN epsilon x)=x := by
  have hd : 1-epsilon ≠ 0 := (sub_pos.mpr he).ne'
  unfold finiteN finiteX
  have harg : -(1-epsilon)*(-Real.log ((1-epsilon)*x)/(1-epsilon))=Real.log ((1-epsilon)*x) := by
    field_simp <;> ring
  rw [harg,Real.exp_log (mul_pos (sub_pos.mpr he) hx)]
  field_simp

theorem finiteX_hasDerivAt {epsilon : ℝ} (he : epsilon<1) (N : ℝ) :
    HasDerivAt (finiteX epsilon) (-(1-epsilon)*finiteX epsilon N) N := by
  have hd := ((Real.hasDerivAt_exp (-(1-epsilon)*N)).comp N
    ((hasDerivAt_id N).const_mul (-(1-epsilon)))).div_const (1-epsilon)
  convert! hd using 1 <;> simp [finiteX] <;> ring

theorem finiteN_continuousOn {epsilon : ℝ} (he : epsilon<1) :
    ContinuousOn (finiteN epsilon) (Ioi (0:ℝ)) := by
  exact (((continuous_const.mul continuous_id).continuousOn.log
    (fun x hx => (mul_pos (sub_pos.mpr he) hx).ne')).neg).div_const _

theorem finiteTurnProfile_continuous (r0 Non Noff w : ℝ) :
    Continuous (finiteTurnProfile r0 Non Noff w) := by
  have ht : Continuous Real.tanh := by
    have hfun : Real.tanh = fun x : ℝ => Real.sinh x / Real.cosh x :=
      funext (fun x => Real.tanh_eq_sinh_div_cosh x)
    rw [hfun]
    exact Real.continuous_sinh.div Real.continuous_cosh (fun x => (Real.cosh_pos x).ne')
  unfold finiteTurnProfile
  fun_prop

def finiteTurnAtScale (p : FiniteTurnParameters) (x : ℝ) : ℝ :=
  finiteTurnProfile p.r0 p.Non p.Noff p.width (finiteN p.epsilon x)

def finiteTurnRawHamiltonian (p : FiniteTurnParameters) (x : ℝ) : Mat4 :=
  finiteTurnHamiltonian (finiteTurnC p.epsilon x) (finiteTurnAtScale p x)
    (p.massRatio^2+(finiteTurnAtScale p x)^2)

def finiteTurnRawGenerator (p : FiniteTurnParameters) (x : ℝ) : Mat4 :=
  omega4*finiteTurnRawHamiltonian p x

theorem finiteTurnHamiltonian_transpose (c r m2 : ℝ) :
    (finiteTurnHamiltonian c r m2).transpose=finiteTurnHamiltonian c r m2 := by
  ext ⟨s,i⟩ ⟨t,j⟩
  fin_cases s <;> fin_cases i <;> fin_cases t <;> fin_cases j <;>
    simp [finiteTurnHamiltonian,blockMat4,Mat2.ofEntries,Matrix.transpose_apply]

theorem finiteTurnRawGenerator_hamiltonian (p : FiniteTurnParameters) (x : ℝ) :
    (finiteTurnRawGenerator p x).transpose*omega4+omega4*finiteTurnRawGenerator p x=0 := by
  ext ⟨s,i⟩ ⟨t,j⟩
  fin_cases s <;> fin_cases i <;> fin_cases t <;> fin_cases j <;>
    simp [finiteTurnRawGenerator,finiteTurnRawHamiltonian,finiteTurnHamiltonian,blockMat4,
      omega4,Mat2.omega,Mat2.ofEntries,Matrix.transpose_apply,Matrix.mul_apply,
      Fintype.sum_prod_type,Fin.sum_univ_two] <;> ring

theorem finiteTurnRawGenerator_continuousOn (p : FiniteTurnParameters) :
    ContinuousOn (finiteTurnRawGenerator p) (Ioi (0:ℝ)) := by
  have hc : ContinuousOn (finiteTurnC p.epsilon) (Ioi (0:ℝ)) :=
    continuousOn_const.div (continuous_const.mul continuous_id).continuousOn
      (fun x hx => (mul_pos (sub_pos.mpr p.epsilon_lt_one) hx).ne')
  have hr : ContinuousOn (finiteTurnAtScale p) (Ioi (0:ℝ)) :=
    (finiteTurnProfile_continuous p.r0 p.Non p.Noff p.width).comp_continuousOn
      (finiteN_continuousOn p.epsilon_lt_one)
  have hH : ContinuousOn (finiteTurnRawHamiltonian p) (Ioi (0:ℝ)) := by
    apply continuousOn_pi.2
    rintro ⟨s,i⟩
    apply continuousOn_pi.2
    rintro ⟨t,j⟩
    fin_cases s <;> fin_cases i <;> fin_cases t <;> fin_cases j <;>
      simp only [finiteTurnRawHamiltonian,finiteTurnHamiltonian,blockMat4,Mat2.ofEntries,
        Matrix.smul_apply,smul_eq_mul] <;> norm_num <;> fun_prop
  exact continuousOn_const.mul hH

theorem finiteTurnRawGenerator_locally_integrable (p : FiniteTurnParameters) :
    ∀ b>0,∀ c>0,IntervalIntegrable (finiteTurnRawGenerator p) volume b c := by
  intro b hb c hc
  exact ((finiteTurnRawGenerator_continuousOn p).mono
    (fun t ht => positive_of_mem_uIcc hb hc ht)).intervalIntegrable

/-- E-fold Hamiltonian obtained by the actual decreasing x(N) change of time. -/
def finiteTurnNHamiltonian (alpha r m2 : ℝ) : Mat4 :=
  blockMat4 (Mat2.ofEntries alpha 1 1 alpha)
    (Mat2.ofEntries 0 0 (-r) 0) (Mat2.ofEntries 0 (-r) 0 0)
    (Mat2.ofEntries (alpha+m2/alpha) 1 1 alpha)

theorem finite_turn_time_hamiltonian (alpha r m2 : ℝ) (ha : alpha ≠ 0) :
    (-alpha) • finiteTurnHamiltonian (1/alpha) r m2=finiteTurnNHamiltonian alpha r m2 := by
  ext ⟨s,i⟩ ⟨t,j⟩
  fin_cases s <;> fin_cases i <;> fin_cases t <;> fin_cases j <;>
    simp [finiteTurnHamiltonian,finiteTurnNHamiltonian,blockMat4,Mat2.ofEntries] <;>
    field_simp <;> ring

theorem finite_turn_time_generator (alpha r m2 : ℝ) (ha : alpha ≠ 0) :
    (-alpha) • finiteTurnGenerator (1/alpha) r m2=omega4*finiteTurnNHamiltonian alpha r m2 := by
  rw [finiteTurnGenerator,← Matrix.mul_smul,finite_turn_time_hamiltonian alpha r m2 ha]

/-- The manuscript benchmark parameters are exact rationals. -/
def originalFiniteTurn : FiniteTurnParameters where
  epsilon := 1/10000
  epsilon_nonneg := by norm_num
  epsilon_lt_one := by norm_num
  r0 := 6/5
  Non := -5/2
  Noff := 3/2
  width := 3/10
  width_pos := by norm_num
  massRatio := 1/2

def finiteTurnInitialScale : ℝ := 250
def finiteTurnReplacementScale : ℝ := 20

theorem original_finite_turn_surfaces (p : FiniteTurnParameters) :
    finiteX p.epsilon (finiteN p.epsilon 250)=250 ∧
      finiteX p.epsilon (finiteN p.epsilon 20)=20 :=
  ⟨finiteX_finiteN p.epsilon_lt_one (by norm_num),
   finiteX_finiteN p.epsilon_lt_one (by norm_num)⟩

end Mukanov

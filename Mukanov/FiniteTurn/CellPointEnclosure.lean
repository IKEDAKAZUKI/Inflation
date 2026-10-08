import Mukanov.Analysis.IntervalMatrix
import Mukanov.FiniteTurn.CellTimeBudget

/-! Exact original preparation times and point/interval evaluation of the
accepted rational cells. Neither time is replaced by a rounded initial surface. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mukanov
open Set
open scoped Matrix.Norms.L2Operator

def FiniteTurnCellData.coordinateInterval (c : FiniteTurnCellData) (T : DyadicInterval) : DyadicInterval :=
  ((T.sub (DyadicInterval.point c.midpoint)).scale (1/c.radius)).round cellBits

theorem finite_cell_coordinate_interval (c : FiniteTurnCellData) {T : DyadicInterval} {N : ℝ}
    (ht : T.Contains N) : (c.coordinateInterval T).Contains (c.coordinate N) := by
  have h := DyadicInterval.scale_sound (1/c.radius)
    (DyadicInterval.sub_sound ht (DyadicInterval.point_sound c.midpoint))
  apply DyadicInterval.round_sound cellBits
  have he : ((1/c.radius:ℚ):ℝ)*(N-(c.midpoint:ℝ))=c.coordinate N := by
    unfold FiniteTurnCellData.coordinate
    push_cast
    ring
  simpa only [he] using h

def FiniteTurnCellData.approximationInterval (c : FiniteTurnCellData) (T : DyadicInterval) : MatrixInterval :=
  fun i j => dyadicPolynomialInterval cellBits (c.propagator i j) (c.coordinateInterval T)

theorem finite_cell_approximation_interval (c : FiniteTurnCellData) {T : DyadicInterval} {N : ℝ}
    (ht : T.Contains N) : (c.approximationInterval T).Contains (c.approximation N) := by
  intro i j
  have h := dyadic_polynomial_interval_sound cellBits (c.propagator i j)
    (finite_cell_coordinate_interval c ht)
  change (c.approximationInterval T i j).Contains _ at h
  convert h using 1
  change (1/(2:ℝ)^cellBits)*integerPolynomial (c.propagator i j) (c.coordinate N)=_
  ring

theorem finite_cell_interval_membership (c : FiniteTurnCellData) {T : DyadicInterval} {N : ℝ}
    (hwin : c.left ≤ T.lo ∧ T.hi ≤ c.right) (ht : T.Contains N) :
    N ∈ Icc (c.left:ℝ) (c.right:ℝ) :=
  ⟨(show (c.left:ℝ) ≤ (T.lo:ℝ) from by exact_mod_cast hwin.1).trans ht.1,
    ht.2.trans (show (T.hi:ℝ) ≤ (c.right:ℝ) from by exact_mod_cast hwin.2)⟩

def FiniteTurnCellData.solutionInterval (c : FiniteTurnCellData) (T : DyadicInterval) (e : ℚ) : MatrixInterval :=
  (c.approximationInterval T).inflate e

theorem finite_cell_solution_interval (c : FiniteTurnCellData) (F : ℝ → Mat4)
    {T : DyadicInterval} {N : ℝ} {e : ℚ} (ht : T.Contains N)
    (he : ‖F N-c.approximation N‖ ≤ (e:ℝ)) :
    (c.solutionInterval T e).Contains (F N) :=
  MatrixInterval.inflate_sound (finite_cell_approximation_interval c ht) he

def OriginalPreparationTimeCheck (x : ℚ) (T : DyadicInterval) : Prop :=
  |(-(9999/10000)*T.lo)/2^12| ≤ 1 ∧ |(-(9999/10000)*T.hi)/2^12| ≤ 1 ∧
  (9999/10000)*x ≤ (rationalExpInterval 160 12 (-(9999/10000)*T.lo)).lo ∧
  (rationalExpInterval 160 12 (-(9999/10000)*T.hi)).hi ≤ (9999/10000)*x

instance (x : ℚ) (T : DyadicInterval) : Decidable (OriginalPreparationTimeCheck x T) := by
  unfold OriginalPreparationTimeCheck
  infer_instance

theorem original_preparation_time_enclosure (x : ℚ) (hx : 0<x) (T : DyadicInterval)
    (h : OriginalPreparationTimeCheck x T) :
    T.Contains (finiteN originalFiniteTurn.epsilon (x:ℝ)) := by
  rcases h with ⟨ha,hb,hlo,hhi⟩
  let r : ℝ := ((9999/10000:ℚ):ℝ)
  have hr : 0<r := by norm_num [r]
  have hx' : (0:ℝ)<(x:ℝ) := by exact_mod_cast hx
  have hEq : Real.exp (-r*finiteN originalFiniteTurn.epsilon (x:ℝ))=r*(x:ℝ) := by
    have he : -r*finiteN originalFiniteTurn.epsilon (x:ℝ)=Real.log (r*(x:ℝ)) := by
      norm_num [finiteN,originalFiniteTurn,r] <;> ring
    rw [he,Real.exp_log (mul_pos hr hx')]
  have hL := (rational_exp_interval_sound 160 12 (-(9999/10000)*T.lo) ha).1
  have hU := (rational_exp_interval_sound 160 12 (-(9999/10000)*T.hi) hb).2
  have hlo' : r*(x:ℝ) ≤ Real.exp (-r*(T.lo:ℝ)) := by
    have hc : r*(x:ℝ) ≤ ((rationalExpInterval 160 12 (-(9999/10000)*T.lo)).lo:ℝ) := by
      simp only [r]
      exact_mod_cast hlo
    simpa only [Rat.cast_mul,Rat.cast_neg,r] using hc.trans hL
  have hhi' : Real.exp (-r*(T.hi:ℝ)) ≤ r*(x:ℝ) := by
    have hc : ((rationalExpInterval 160 12 (-(9999/10000)*T.hi)).hi:ℝ) ≤ r*(x:ℝ) := by
      simp only [r]
      exact_mod_cast hhi
    simpa only [Rat.cast_mul,Rat.cast_neg,r] using hU.trans hc
  rw [← hEq] at hlo' hhi'
  have hleft := Real.exp_le_exp.mp hlo'
  have hright := Real.exp_le_exp.mp hhi'
  exact ⟨by nlinarith,by nlinarith⟩

end Mukanov

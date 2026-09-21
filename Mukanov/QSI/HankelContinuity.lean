import Mukanov.QSI.HankelInput
import Mukanov.QSI.BesselTruncation
import Mathlib.Analysis.Normed.Group.FunctionSeries

namespace Mukanov
open MeasureTheory Filter Topology Set

/-- Reciprocal Gamma is continuous even at the poles of Gamma. -/
lemma real_reciprocal_Gamma_continuous : Continuous (fun a : ℝ => (Real.Gamma a)⁻¹) := by
  have h := Complex.continuous_re.comp
    (Complex.differentiable_one_div_Gamma.continuous.comp Complex.continuous_ofReal)
  simpa [Function.comp_def,Complex.Gamma_ofReal] using h

lemma real0F1Term_joint_continuous (n : ℕ) :
    Continuous (fun p : ℝ×ℝ => real0F1Term p.1 p.2 n) := by
  have hg : Continuous (fun p : ℝ×ℝ => (Real.Gamma (p.1+n))⁻¹) :=
    real_reciprocal_Gamma_continuous.comp (continuous_fst.add continuous_const)
  unfold real0F1Term
  exact (continuous_const.mul hg).mul (continuous_snd.pow n)

lemma real0F1_zero_add_tail (a x : ℝ) :
    real0F1 a x=real0F1Term a x 0+∑' n : ℕ, real0F1Term a x (n+1) := by
  have h := (real0F1Term_hasSum a x).summable.sum_add_tsum_nat_add 1
  simpa only [Finset.sum_range_one,(real0F1Term_hasSum a x).tsum_eq] using h.symm

/-- Joint continuity follows from a locally uniform geometric majorant, not
from pointwise convergence plus compactness. The same majorant controls every
parameter in the explicit local set used in the proof. -/
theorem real0F1_joint_continuousAt {a x : ℝ} (ha : -1/2 < a) (hx : |x| < 1/2) :
    ContinuousAt (fun p : ℝ×ℝ => real0F1 p.1 p.2) (a,x) := by
  let C := |real0F1Term a x 1|+1
  let S : Set (ℝ×ℝ) := {p | -1/2 < p.1 ∧ |p.2| < 1/2 ∧ |real0F1Term p.1 p.2 1| < C}
  have hopen : IsOpen S := (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_snd.abs continuous_const).inter
      (isOpen_lt (real0F1Term_joint_continuous 1).abs continuous_const))
  have hmem : (a,x) ∈ S := ⟨ha,hx,by dsimp [C]; linarith⟩
  have hb (n : ℕ) (p : ℝ×ℝ) (hp : p ∈ S) :
      ‖real0F1Term p.1 p.2 (n+1)‖ ≤ C*(1/2:ℝ)^n := by
    induction n with
    | zero => simpa only [zero_add,pow_zero,mul_one,Real.norm_eq_abs] using hp.2.2.le
    | succ n ih =>
      have hr := real0F1Term_tail_ratio hp.1.le hp.2.1.le (n := n+1) (by omega)
      rw [Real.norm_eq_abs] at ih ⊢
      have hs := mul_le_mul_of_nonneg_left ih (by norm_num : (0:ℝ) ≤ 1/2)
      rw [pow_succ]
      nlinarith only [hr,hs]
  have hu : Summable (fun n : ℕ => C*(1/2:ℝ)^n) :=
    (summable_geometric_of_norm_lt_one (by norm_num : ‖(1/2:ℝ)‖ < 1)).mul_left C
  have hc := continuousOn_tsum (s := S) (fun n => (real0F1Term_joint_continuous (n+1)).continuousOn) hu hb
  have ht := hc.continuousAt (hopen.mem_nhds hmem)
  have h := (real0F1Term_joint_continuous 0).continuousAt.add ht
  change ContinuousAt (fun p : ℝ×ℝ => real0F1Term p.1 p.2 0+∑' n : ℕ, real0F1Term p.1 p.2 (n+1)) (a,x) at h
  simpa only [← real0F1_zero_add_tail] using h

/-- Canonical J is jointly continuous in order and positive argument on the
local chart covering all four Bessel orders at the benchmark. -/
theorem qsiBesselJ_joint_continuousAt {nu z : ℝ}
    (hnu : -3/2 < nu) (hz : 0 < z) (hz1 : z < 1) :
    ContinuousAt (fun p : ℝ×ℝ => qsiBesselJ p.1 p.2) (nu,z) := by
  have hx : |(-z^2/4:ℝ)| < 1/2 := by rw [abs_of_nonpos (by nlinarith)]; nlinarith
  have hF := (real0F1_joint_continuousAt (a := nu+1) (by linarith) hx).comp
    (x := (nu,z)) (by fun_prop : ContinuousAt (fun p : ℝ×ℝ => (p.1+1,-p.2^2/4)) (nu,z))
  have hp : ContinuousAt (fun p : ℝ×ℝ => (p.2/2)^p.1) (nu,z) :=
    (continuous_snd.continuousAt.div_const 2).rpow continuous_fst.continuousAt
      (Or.inl (by positivity : z/2 ≠ 0))
  exact hp.mul hF

/-- Only the noninteger chart is used for Y; its denominator is explicitly
bounded away from zero locally by continuity. -/
theorem qsiBesselY_joint_continuousAt {nu z : ℝ}
    (hlo : -3/2 < nu) (hhi : nu < 3/2) (hz : 0 < z) (hz1 : z < 1)
    (hs : Real.sin (Real.pi*nu) ≠ 0) :
    ContinuousAt (fun p : ℝ×ℝ => qsiBesselYNoninteger p.1 p.2) (nu,z) := by
  have hJ := qsiBesselJ_joint_continuousAt hlo hz hz1
  have hJm := (qsiBesselJ_joint_continuousAt (nu := -nu) (by linarith) hz hz1).comp
    (x := (nu,z)) (by fun_prop : ContinuousAt (fun p : ℝ×ℝ => (-p.1,p.2)) (nu,z))
  unfold qsiBesselYNoninteger
  exact ((by fun_prop : ContinuousAt (fun p : ℝ×ℝ => Real.cos (Real.pi*p.1)) (nu,z)).mul hJ).sub hJm |>.div (by fun_prop) hs

/-- All four real Bessel values in the actual Hankel moments vary continuously
on a neighborhood of the original physical benchmark. -/
theorem qsiHankelSQ_joint_continuousAt {nu z : ℝ}
    (hlo : 0 < nu) (hhi : nu < 3/2) (hz : 0 < z) (hz1 : z < 1)
    (hs : Real.sin (Real.pi*nu) ≠ 0) :
    ContinuousAt (fun p : ℝ×ℝ => qsiHankelS p.1 p.2) (nu,z) ∧
    ContinuousAt (fun p : ℝ×ℝ => qsiHankelQ p.1 p.2) (nu,z) := by
  have hJ := qsiBesselJ_joint_continuousAt (by linarith : -3/2 < nu) hz hz1
  have hY := qsiBesselY_joint_continuousAt (by linarith) hhi hz hz1 hs
  have hsin : Real.sin (Real.pi*(nu-1)) ≠ 0 := by
    rw [mul_sub,mul_one,Real.sin_sub_pi]
    exact neg_ne_zero.mpr hs
  have hm : ContinuousAt (fun p : ℝ×ℝ => (p.1-1,p.2)) (nu,z) := by fun_prop
  have hJm := (qsiBesselJ_joint_continuousAt (nu := nu-1) (by linarith) hz hz1).comp (x := (nu,z)) hm
  have hYm := (qsiBesselY_joint_continuousAt (nu := nu-1) (by linarith) (by linarith) hz hz1 hsin).comp (x := (nu,z)) hm
  unfold qsiHankelS qsiHankelQ
  constructor <;> fun_prop

end Mukanov

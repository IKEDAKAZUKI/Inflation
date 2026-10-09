import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

namespace Inflation
open MeasureTheory Set Filter Topology intervalIntegral

noncomputable def realTail (g : ℝ → ℝ) (x : ℝ) : ℝ := ∫ u in Ioi x, g u

lemma realTail_primitive {g : ℝ → ℝ} (hg : Integrable g) (a : ℝ) :
    realTail g = fun x => realTail g a - ∫ u in a..x, g u := by
  funext x
  have h := intervalIntegral.integral_interval_add_Ioi
    (hg.integrableOn (s := Ioi a)) (hg.integrableOn (s := Ioi x))
  dsimp [realTail]
  linarith

lemma realTail_continuous {g : ℝ → ℝ} (hg : Integrable g) : Continuous (realTail g) := by
  rw [realTail_primitive hg 0]
  exact continuous_const.sub (hg.continuous_primitive 0)

lemma realTail_nonneg {g : ℝ → ℝ} (hg : ∀ u, 0 ≤ g u) (x : ℝ) : 0 ≤ realTail g x :=
  integral_nonneg hg

lemma realTail_le_integral {g : ℝ → ℝ} (hgi : Integrable g) (hg : ∀ u, 0 ≤ g u) (x : ℝ) :
    realTail g x ≤ ∫ u, g u := setIntegral_le_integral hgi (Eventually.of_forall hg)

lemma realTail_absolutelyContinuous {g : ℝ → ℝ} (hg : Integrable g) (a b : ℝ) :
    AbsolutelyContinuousOnInterval (realTail g) a b := by
  rw [realTail_primitive hg a]
  have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ => realTail g a) a b := by
    simp only [AbsolutelyContinuousOnInterval, dist_self, Finset.sum_const_zero]
    exact tendsto_const_nhds
  exact hc.fun_sub (hg.intervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)

lemma realTail_ae_derivative {g : ℝ → ℝ} (hg : Integrable g) :
    ∀ᵐ x, HasDerivAt (realTail g) (-g x) x := by
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hg.locallyIntegrable] with x hx
  rw [realTail_primitive hg 0]
  convert! (hasDerivAt_const x (realTail g 0)).sub (hx 0) using 1 <;> simp

lemma realTail_pow_absolutelyContinuous {g : ℝ → ℝ} (hg : Integrable g) (a b : ℝ) (n : ℕ) :
    AbsolutelyContinuousOnInterval (fun x => realTail g x ^ n) a b := by
  induction n with
  | zero =>
    simp only [pow_zero, AbsolutelyContinuousOnInterval, dist_self, Finset.sum_const_zero]
    exact tendsto_const_nhds
  | succ n ih => simpa only [pow_succ] using ih.fun_mul (realTail_absolutelyContinuous hg a b)

lemma realTail_weight_integrable {g : ℝ → ℝ} (hgi : Integrable g)
    (hg : ∀ u, 0 ≤ g u) (n : ℕ) : Integrable (fun u => g u * realTail g u ^ n) := by
  apply hgi.mul_bdd (c := (∫ u, g u) ^ n) ((realTail_continuous hgi).pow n).aestronglyMeasurable
  filter_upwards with u
  change ‖realTail g u ^ n‖ ≤ (∫ u, g u) ^ n
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (realTail_nonneg hg u) n)]
  exact pow_le_pow_left₀ (realTail_nonneg hg u) (realTail_le_integral hgi hg u) n

/-- Exact finite-interval factorial recurrence for a merely integrable
nonnegative coefficient. Absolute continuity and a.e. differentiation, not
classical differentiability of g, justify the fundamental theorem. -/
theorem realTail_power_interval {g : ℝ → ℝ} (hgi : Integrable g)
    (hg : ∀ u, 0 ≤ g u) (n : ℕ) (a b : ℝ) :
    ((n + 1 : ℕ) : ℝ) * (∫ u in a..b, g u * realTail g u ^ n) =
      realTail g a ^ (n+1) - realTail g b ^ (n+1) := by
  have hd : ∀ᵐ x, deriv (fun u => realTail g u ^ (n+1)) x =
      -(((n+1 : ℕ):ℝ) * (g x * realTail g x ^ n)) := by
    filter_upwards [realTail_ae_derivative hgi] with x hx
    change deriv (realTail g ^ (n+1)) x = _
    rw [(hx.pow (n+1)).deriv]
    simp only [Nat.add_sub_cancel]
    ring
  have hft := (realTail_pow_absolutelyContinuous hgi a b (n+1)).integral_deriv_eq_sub
  have hi : (∫ u in a..b, deriv (fun x => realTail g x ^ (n+1)) u) =
      -(((n+1 : ℕ):ℝ) * (∫ u in a..b, g u * realTail g u ^ n)) := by
    have he := intervalIntegral.integral_congr_ae (a := a) (b := b) (hd.mono (fun x hx _ => hx))
    rw [he]
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul]
  rw [hi] at hft
  linarith

/-- The variable-coefficient tail identity that produces the factorial in
successive Volterra iterates, valid for nonnegative L1 coefficients. -/
theorem realTail_power_integral {g : ℝ → ℝ} (hgi : Integrable g)
    (hg : ∀ u, 0 ≤ g u) (n : ℕ) (a : ℝ) :
    (∫ u in Ioi a, g u * realTail g u ^ n) =
      realTail g a ^ (n+1) / ((n+1 : ℕ):ℝ) := by
  have ht : Tendsto (realTail g) atTop (𝓝 (0:ℝ)) := tendsto_integral_Ioi_zero tendsto_id
  have hint := intervalIntegral_tendsto_integral_Ioi a
    ((realTail_weight_integrable hgi hg n).integrableOn (s := Ioi a)) tendsto_id
  have hleft := hint.const_mul (((n+1 : ℕ):ℝ))
  have hc : Tendsto (fun _ : ℝ => realTail g a ^ (n+1)) atTop (𝓝 (realTail g a ^ (n+1))) := tendsto_const_nhds
  have hright := hc.sub (ht.pow (n+1))
  have hlim : ((n+1 : ℕ):ℝ) * (∫ u in Ioi a, g u * realTail g u ^ n) =
      realTail g a ^ (n+1) := by
    have he : (fun b => ((n+1 : ℕ):ℝ) * (∫ u in a..b, g u * realTail g u ^ n)) =
        (fun b => realTail g a ^ (n+1) - realTail g b ^ (n+1)) :=
      funext (fun b => realTail_power_interval hgi hg n a b)
    simp only [id_eq] at hleft
    rw [he] at hleft
    simpa only [zero_pow (by omega : n+1 ≠ 0), sub_zero] using tendsto_nhds_unique hleft hright
  apply (eq_div_iff (by positivity : ((n+1 : ℕ):ℝ) ≠ 0)).mpr
  simpa only [mul_comm] using hlim

end Inflation

import Mukanov.Symplectic.StableFrequency
import Mukanov.Analysis.DyadicInterval

/-! Rational strict bounds for the original smaller symplectic frequency.
The spectral polynomial controls cancellation and the exponential bounds
certify the logarithm. All elementary acceptance arithmetic uses the kernel. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mukanov.Sp4

theorem smaller_frequency_polynomial (V : Phase) (hV : V.PosDef) :
    (smallestSymplecticFrequency V)^4-symplecticDelta V*(smallestSymplecticFrequency V)^2+Matrix.det V=0 ∧
      2*(smallestSymplecticFrequency V)^2 ≤ symplecticDelta V := by
  obtain ⟨a,b,S,ha,hb,hS,hD⟩ := original_two_mode_williamson V hV
  rw [williamson_smallest_frequency V S a b ha hb hS hD,
    williamson_original_delta V S a b hS hD,williamson_original_determinant V S a b hS hD]
  by_cases hab : a ≤ b
  · rw [min_eq_left hab]
    exact ⟨by ring,by nlinarith [sq_nonneg (b-a),mul_nonneg (sub_nonneg.mpr hab) (add_nonneg ha.le hb.le)]⟩
  · rw [min_eq_right (le_of_not_ge hab)]
    exact ⟨by ring,by nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_not_ge hab)) (add_nonneg ha.le hb.le)]⟩

theorem fifth_frequency_rational_enclosure (V : Phase) (hV : V.PosDef)
    (hdelta : (28496/10000:ℝ) ≤ symplecticDelta V ∧ symplecticDelta V ≤ 28509/10000)
    (hdet : (5764/10000:ℝ) ≤ Matrix.det V ∧ Matrix.det V ≤ 5769/10000) :
    (4679/10000:ℝ) < smallestSymplecticFrequency V ∧ smallestSymplecticFrequency V < 4684/10000 := by
  let s := smallestSymplecticFrequency V
  let r := s^2
  let d := symplecticDelta V
  let v := Matrix.det V
  have hs : 0<s := (original_positive_symplectic_frequencies V hV).1
  have hp := smaller_frequency_polynomial V hV
  have hz : r^2-d*r+v=0 := by dsimp [r,d,v,s]; nlinarith [hp.1]
  have hhalf : 2*r ≤ d := hp.2
  have hlow : 0<((4679/10000:ℝ)^2)^2-d*(4679/10000:ℝ)^2+v := by
    dsimp [d,v]
    nlinarith [hdelta.2,hdet.1]
  have hupp : ((4684/10000:ℝ)^2)^2-d*(4684/10000:ℝ)^2+v<0 := by
    dsimp [d,v]
    nlinarith [hdelta.1,hdet.2]
  have hrlo : (4679/10000:ℝ)^2<r := by
    by_contra hh
    have hle : r ≤ (4679/10000:ℝ)^2 := le_of_not_gt hh
    have hm : 0 ≤ ((4679/10000:ℝ)^2-r)*(d-(4679/10000:ℝ)^2-r) :=
      mul_nonneg (sub_nonneg.mpr hle) (by dsimp [d]; nlinarith [hdelta.1])
    nlinarith
  have hrhi : r<(4684/10000:ℝ)^2 := by
    by_contra hh
    have hle : (4684/10000:ℝ)^2 ≤ r := le_of_not_gt hh
    have hm : 0 ≤ (r-(4684/10000:ℝ)^2)*(d-r-(4684/10000:ℝ)^2) :=
      mul_nonneg (sub_nonneg.mpr hle) (by linarith)
    nlinarith
  change (4679/10000:ℝ)<s ∧ s<4684/10000
  dsimp [r] at hrlo hrhi
  constructor <;> nlinarith

end Mukanov.Sp4
namespace Mukanov

theorem fifth_log_lower_exponential :
    (1171/1250:ℚ)<(rationalExpInterval 160 12 (-13/200)).lo := by decide +kernel

theorem fifth_log_upper_exponential :
    (rationalExpInterval 160 12 (-3/40)).hi<(4679/5000:ℚ) := by decide +kernel

theorem fifth_logarithm_rounding {s : ℝ}
    (hs : (4679/10000:ℝ)<s ∧ s<4684/10000) :
    (13/200:ℝ) < max 0 (-Real.log (2*s)) ∧ max 0 (-Real.log (2*s)) < 3/40 := by
  have hp : 0<2*s := by linarith
  have hEL := (rational_exp_interval_sound 160 12 (-13/200) (by norm_num)).1
  have hEU := (rational_exp_interval_sound 160 12 (-3/40) (by norm_num)).2
  have hL : (1171/1250:ℝ)<Real.exp (-(13/200:ℝ)) := by
    have hc := (Rat.cast_lt (K := ℝ)).mpr fifth_log_lower_exponential
    have h := hc.trans_le hEL
    norm_num only [Rat.cast_div,Rat.cast_neg,Rat.cast_ofNat] at h
    exact h
  have hU : Real.exp (-(3/40:ℝ))<(4679/5000:ℝ) := by
    have hc := (Rat.cast_lt (K := ℝ)).mpr fifth_log_upper_exponential
    have h := hEU.trans_lt hc
    norm_num only [Rat.cast_div,Rat.cast_neg,Rat.cast_ofNat] at h
    exact h
  have hlogL : Real.log (2*s)< -(13/200:ℝ) :=
    Real.exp_lt_exp.mp (by rw [Real.exp_log hp]; linarith [hs.2])
  have hlogU : -(3/40:ℝ)<Real.log (2*s) :=
    Real.exp_lt_exp.mp (by rw [Real.exp_log hp]; linarith [hs.1])
  rw [max_eq_right (show 0 ≤ -Real.log (2*s) by linarith)]
  constructor <;> linarith

end Mukanov

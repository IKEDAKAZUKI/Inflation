import Mukanov.QSI.RationalBounds

/-! Rational interval arithmetic with outward dyadic rounding. Computations
produce finite data, and the following real inequalities certify its meaning. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mukanov

structure DyadicInterval where
  lo : ℚ
  hi : ℚ
  deriving DecidableEq, Repr

def DyadicInterval.Contains (I : DyadicInterval) (x : ℝ) : Prop :=
  (I.lo:ℝ) ≤ x ∧ x ≤ (I.hi:ℝ)

def dyadicFloor (bits : ℕ) (x : ℚ) : ℚ := (Int.floor (x*2^bits):ℚ)/2^bits

def dyadicCeil (bits : ℕ) (x : ℚ) : ℚ := (Int.ceil (x*2^bits):ℚ)/2^bits

theorem dyadic_floor_le (bits : ℕ) (x : ℚ) : dyadicFloor bits x ≤ x := by
  unfold dyadicFloor
  apply (div_le_iff₀ (by positivity : (0:ℚ)<2^bits)).mpr
  exact Int.floor_le _

theorem le_dyadic_ceil (bits : ℕ) (x : ℚ) : x ≤ dyadicCeil bits x := by
  unfold dyadicCeil
  apply (le_div_iff₀ (by positivity : (0:ℚ)<2^bits)).mpr
  exact Int.le_ceil _

def DyadicInterval.round (bits : ℕ) (I : DyadicInterval) : DyadicInterval :=
  ⟨dyadicFloor bits I.lo,dyadicCeil bits I.hi⟩

theorem DyadicInterval.round_sound (bits : ℕ) {I : DyadicInterval} {x : ℝ}
    (h : I.Contains x) : (I.round bits).Contains x := by
  constructor
  · exact (show ((dyadicFloor bits I.lo):ℝ) ≤ (I.lo:ℝ) from by exact_mod_cast dyadic_floor_le bits I.lo).trans h.1
  · exact h.2.trans (show (I.hi:ℝ) ≤ ((dyadicCeil bits I.hi):ℝ) from by exact_mod_cast le_dyadic_ceil bits I.hi)

def DyadicInterval.mul (I J : DyadicInterval) : DyadicInterval :=
  ⟨min (min (I.lo*J.lo) (I.lo*J.hi)) (min (I.hi*J.lo) (I.hi*J.hi)),
   max (max (I.lo*J.lo) (I.lo*J.hi)) (max (I.hi*J.lo) (I.hi*J.hi))⟩

theorem DyadicInterval.mul_sound {I J : DyadicInterval} {x y : ℝ}
    (hx : I.Contains x) (hy : J.Contains y) : (I.mul J).Contains (x*y) := by
  apply rationalBound_mul hx hy
  all_goals
    norm_cast
    simp [DyadicInterval.mul,min_le_iff,le_max_iff]

def DyadicInterval.square (bits : ℕ) (I : DyadicInterval) : DyadicInterval :=
  (I.mul I).round bits

theorem DyadicInterval.square_sound (bits : ℕ) {I : DyadicInterval} {x : ℝ}
    (h : I.Contains x) : (I.square bits).Contains (x*x) :=
  DyadicInterval.round_sound bits (DyadicInterval.mul_sound h h)

def DyadicInterval.squareIter (bits : ℕ) : ℕ → DyadicInterval → DyadicInterval
  | 0,I => I
  | n+1,I => (I.squareIter bits n).square bits

theorem DyadicInterval.squareIter_exp_sound (bits n : ℕ) {I : DyadicInterval} {x : ℝ}
    (h : I.Contains (Real.exp x)) :
    (I.squareIter bits n).Contains (Real.exp ((2:ℝ)^n*x)) := by
  induction n with
  | zero => simpa [DyadicInterval.squareIter] using h
  | succ n ih =>
    have hs := DyadicInterval.square_sound bits ih
    have he : (2:ℝ)^(n+1)*x=2^n*x+2^n*x := by ring
    simpa only [DyadicInterval.squareIter,he,Real.exp_add] using hs

def rationalExpTaylor18 (x : ℚ) : ℚ := ∑ k ∈ Finset.range 18,x^k/(k.factorial:ℚ)

def rationalExpRemainder18 (x : ℚ) : ℚ := |x|^18*(19/((Nat.factorial 18:ℚ)*18))

def smallExpInterval (bits : ℕ) (x : ℚ) : DyadicInterval :=
  (DyadicInterval.mk (rationalExpTaylor18 x-rationalExpRemainder18 x)
    (rationalExpTaylor18 x+rationalExpRemainder18 x)).round bits

theorem small_exp_interval_sound (bits : ℕ) (x : ℚ) (hx : |x| ≤ 1) :
    (smallExpInterval bits x).Contains (Real.exp (x:ℝ)) := by
  apply DyadicInterval.round_sound bits
  have h := Real.exp_bound (show |(x:ℝ)| ≤ 1 from by exact_mod_cast hx) (by norm_num : 0<(18:ℕ))
  change |Real.exp (x:ℝ)-expTaylor18 (x:ℝ)| ≤ expRemainder18 (x:ℝ) at h
  have ht : (rationalExpTaylor18 x:ℝ)=expTaylor18 (x:ℝ) := by
    simp [rationalExpTaylor18,expTaylor18]
  have hr : (rationalExpRemainder18 x:ℝ)=expRemainder18 (x:ℝ) := by
    simp [rationalExpRemainder18,expRemainder18]
  change ((rationalExpTaylor18 x-rationalExpRemainder18 x:ℚ):ℝ) ≤ _ ∧
    _ ≤ ((rationalExpTaylor18 x+rationalExpRemainder18 x:ℚ):ℝ)
  push_cast
  rw [ht,hr]
  exact ⟨by linarith [(abs_le.mp h).1],by linarith [(abs_le.mp h).2]⟩

def rationalExpInterval (bits steps : ℕ) (x : ℚ) : DyadicInterval :=
  (smallExpInterval bits (x/2^steps)).squareIter bits steps

theorem rational_exp_interval_sound (bits steps : ℕ) (x : ℚ)
    (hx : |x/2^steps| ≤ 1) :
    (rationalExpInterval bits steps x).Contains (Real.exp (x:ℝ)) := by
  have h := DyadicInterval.squareIter_exp_sound bits steps (small_exp_interval_sound bits (x/2^steps) hx)
  have he : (2:ℝ)^steps*((x/2^steps:ℚ):ℝ)=(x:ℝ) := by push_cast; field_simp
  simpa only [rationalExpInterval,he] using h

end Mukanov

import Mukanov.Analysis.IntervalMatrix

/-! Fixed-denominator integer intervals with proved real semantics. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mukanov
namespace IntegerInterval

def denominator : ℤ := 2^128

theorem denominator_pos : (0:ℝ)<(denominator:ℝ) := by norm_num [denominator]
theorem denominator_ne : denominator ≠ 0 := by norm_num [denominator]

structure Interval where
  lo : ℤ
  hi : ℤ
  deriving DecidableEq, Repr

def Interval.Contains (I : Interval) (x : ℝ) : Prop :=
  (I.lo:ℝ) ≤ (denominator:ℝ)*x ∧ (denominator:ℝ)*x ≤ (I.hi:ℝ)

def exactInt (a : ℤ) : Interval := ⟨a*denominator,a*denominator⟩
def coefficient (a : ℤ) : Interval := ⟨a,a⟩
def add (I J : Interval) : Interval := ⟨I.lo+J.lo,I.hi+J.hi⟩
def neg (I : Interval) : Interval := ⟨-I.hi,-I.lo⟩
def sub (I J : Interval) : Interval := add I (neg J)

def cornerLo (I J : Interval) : ℤ := min (min (I.lo*J.lo) (I.lo*J.hi)) (min (I.hi*J.lo) (I.hi*J.hi))
def cornerHi (I J : Interval) : ℤ := max (max (I.lo*J.lo) (I.lo*J.hi)) (max (I.hi*J.lo) (I.hi*J.hi))
def mul (I J : Interval) : Interval :=
  ⟨cornerLo I J/denominator,-((-cornerHi I J)/denominator)⟩

def ofRational (a b : ℚ) : Interval :=
  ⟨Int.floor (a*(denominator:ℚ)),Int.ceil (b*(denominator:ℚ))⟩
def ofDyadic (I : DyadicInterval) : Interval := ofRational I.lo I.hi

theorem exact_contains (a : ℤ) : (exactInt a).Contains (a:ℝ) := by
  constructor <;> simp [Interval.Contains,exactInt,Int.cast_mul,mul_comm]

theorem coefficient_contains (a : ℤ) : (coefficient a).Contains ((a:ℝ)/(denominator:ℝ)) := by
  have hd := denominator_pos.ne'
  constructor <;> simp [Interval.Contains,coefficient,mul_div_cancel₀,hd,mul_comm]

theorem add_sound {I J : Interval} {x y : ℝ} (hx : I.Contains x) (hy : J.Contains y) :
    (add I J).Contains (x+y) := by
  rcases hx with ⟨hxl,hxu⟩
  rcases hy with ⟨hyl,hyu⟩
  constructor <;> simp only [add,Int.cast_add] <;> nlinarith

theorem neg_sound {I : Interval} {x : ℝ} (hx : I.Contains x) : (neg I).Contains (-x) := by
  rcases hx with ⟨hl,hu⟩
  constructor <;> simp only [neg,Int.cast_neg] <;> nlinarith

theorem sub_sound {I J : Interval} {x y : ℝ} (hx : I.Contains x) (hy : J.Contains y) :
    (sub I J).Contains (x-y) := by
  simpa only [sub,sub_eq_add_neg] using add_sound hx (neg_sound hy)

theorem mul_sound {I J : Interval} {x y : ℝ} (hx : I.Contains x) (hy : J.Contains y) :
    (mul I J).Contains (x*y) := by
  have hc : RationalBound (cornerLo I J:ℝ) (cornerHi I J:ℝ)
      (((denominator:ℝ)*x)*((denominator:ℝ)*y)) := by
    apply rationalBound_mul hx hy
    all_goals simp [cornerLo,cornerHi,min_le_iff,le_max_iff]
  have hlf : (cornerLo I J/denominator:ℤ)*denominator ≤ cornerLo I J := Int.ediv_mul_le _ denominator_ne
  have huf : (-cornerHi I J/denominator:ℤ)*denominator ≤ -cornerHi I J := Int.ediv_mul_le _ denominator_ne
  have hl : ((cornerLo I J/denominator:ℤ):ℝ)*(denominator:ℝ) ≤ (cornerLo I J:ℝ) := by exact_mod_cast hlf
  have hu : ((-cornerHi I J/denominator:ℤ):ℝ)*(denominator:ℝ) ≤ -(cornerHi I J:ℝ) := by exact_mod_cast huf
  constructor
  · change ((cornerLo I J/denominator:ℤ):ℝ) ≤ (denominator:ℝ)*(x*y)
    apply (mul_le_mul_iff_of_pos_right denominator_pos).mp
    nlinarith [hc.1]
  · change (denominator:ℝ)*(x*y) ≤ ((-((-cornerHi I J)/denominator):ℤ):ℝ)
    simp only [Int.cast_neg]
    apply (mul_le_mul_iff_of_pos_right denominator_pos).mp
    nlinarith [hc.2]

theorem of_dyadic_sound {I : DyadicInterval} {x : ℝ} (hx : I.Contains x) :
    (ofDyadic I).Contains x := by
  have hl : ((Int.floor (I.lo*(denominator:ℚ)):ℤ):ℝ) ≤ (I.lo:ℝ)*(denominator:ℝ) := by
    exact_mod_cast Int.floor_le (I.lo*(denominator:ℚ))
  have hu : (I.hi:ℝ)*(denominator:ℝ) ≤ ((Int.ceil (I.hi*(denominator:ℚ)):ℤ):ℝ) := by
    exact_mod_cast Int.le_ceil (I.hi*(denominator:ℚ))
  constructor
  · exact hl.trans (by simpa only [mul_comm] using mul_le_mul_of_nonneg_right hx.1 denominator_pos.le)
  · exact (show (denominator:ℝ)*x ≤ (I.hi:ℝ)*(denominator:ℝ) from by
      simpa only [mul_comm] using mul_le_mul_of_nonneg_right hx.2 denominator_pos.le).trans hu

theorem lower_positive {I : Interval} {x : ℝ} (hI : 0<I.lo) (hx : I.Contains x) : 0<x := by
  have hl : (0:ℝ)<(I.lo:ℝ) := by exact_mod_cast hI
  by_contra h
  have hprod := mul_nonpos_of_nonneg_of_nonpos denominator_pos.le (le_of_not_gt h)
  linarith [hx.1]

theorem upper_negative {I : Interval} {x : ℝ} (hI : I.hi<0) (hx : I.Contains x) : x<0 := by
  have hu : (I.hi:ℝ)<(0:ℝ) := by exact_mod_cast hI
  by_contra h
  have hprod := mul_nonneg denominator_pos.le (le_of_not_gt h)
  linarith [hx.2]

end IntegerInterval
end Mukanov

import Mukanov.Analysis.IntegerInterval

/-! Interval polynomials keep all occurrences of the normalized time variable
algebraically correlated before interval evaluation. The coefficient choices
may depend on the evaluation point, permitting proved ODE error enclosures. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mukanov
namespace IntegerIntervalPolynomial

abbrev Poly := List IntegerInterval.Interval

def ContainsAt : Poly → ℝ → ℝ → Prop
  | [],_,x => x=0
  | a::p,u,x => ∃ v w,a.Contains v ∧ ContainsAt p u w ∧ x=v+u*w

def add : Poly → Poly → Poly
  | [],q => q
  | p,[] => p
  | a::p,b::q => IntegerInterval.add a b :: add p q

def scale (a : IntegerInterval.Interval) (p : Poly) : Poly := p.map (fun b => IntegerInterval.mul a b)

def mul : Poly → Poly → Poly
  | [],_ => []
  | a::p,q => add (scale a q) (IntegerInterval.exactInt 0 :: mul p q)

def neg (p : Poly) : Poly := scale (IntegerInterval.exactInt (-1)) p
def sub (p q : Poly) : Poly := add p (neg q)

def eval : Poly → IntegerInterval.Interval → IntegerInterval.Interval
  | [],_ => IntegerInterval.exactInt 0
  | a::p,I => IntegerInterval.add a (IntegerInterval.mul I (eval p I))

theorem nil_contains (u : ℝ) : ContainsAt [] u 0 := rfl

theorem constant_contains {I : IntegerInterval.Interval} {u x : ℝ} (h : I.Contains x) :
    ContainsAt [I] u x := ⟨x,0,h,rfl,by ring⟩

theorem tail_contains {p : Poly} {u x : ℝ} (h : ContainsAt p u x) :
    ContainsAt (IntegerInterval.exactInt 0::p) u (u*x) :=
  ⟨0,x,by simpa using IntegerInterval.exact_contains 0,h,by ring⟩

theorem add_contains (p q : Poly) {u x y : ℝ}
    (hx : ContainsAt p u x) (hy : ContainsAt q u y) : ContainsAt (add p q) u (x+y) := by
  induction p generalizing q x y with
  | nil =>
    change x=0 at hx
    simpa only [add,hx,zero_add] using hy
  | cons a p ih =>
    cases q with
    | nil =>
      change y=0 at hy
      simpa only [add,hy,add_zero] using hx
    | cons b q =>
      rcases hx with ⟨v,w,hv,hw,rfl⟩
      rcases hy with ⟨s,t,hs,ht,rfl⟩
      exact ⟨v+s,w+t,IntegerInterval.add_sound hv hs,ih q hw ht,by ring⟩

theorem scale_contains (a : IntegerInterval.Interval) (p : Poly) {u x y : ℝ}
    (ha : a.Contains x) (hp : ContainsAt p u y) : ContainsAt (scale a p) u (x*y) := by
  induction p generalizing y with
  | nil =>
    change y=0 at hp
    simpa only [scale,List.map_nil,ContainsAt,hp,mul_zero]
  | cons b p ih =>
    rcases hp with ⟨v,w,hv,hw,rfl⟩
    exact ⟨x*v,x*w,IntegerInterval.mul_sound ha hv,ih hw,by ring⟩

theorem mul_contains (p q : Poly) {u x y : ℝ}
    (hp : ContainsAt p u x) (hq : ContainsAt q u y) : ContainsAt (mul p q) u (x*y) := by
  induction p generalizing x with
  | nil =>
    change x=0 at hp
    simpa only [mul,ContainsAt,hp,zero_mul]
  | cons a p ih =>
    rcases hp with ⟨v,w,hv,hw,rfl⟩
    have h := add_contains (scale a q) (IntegerInterval.exactInt 0::mul p q)
      (scale_contains a q hv hq) (tail_contains (ih hw))
    have he : v*y+u*(w*y)=(v+u*w)*y := by ring
    simpa only [mul,he] using h

theorem neg_contains (p : Poly) {u x : ℝ} (h : ContainsAt p u x) :
    ContainsAt (neg p) u (-x) := by
  have ha : (IntegerInterval.exactInt (-1)).Contains (-1:ℝ) := by
    simpa only [Int.cast_neg,Int.cast_one] using IntegerInterval.exact_contains (-1)
  simpa only [neg,neg_one_mul] using scale_contains _ p ha h

theorem sub_contains (p q : Poly) {u x y : ℝ}
    (hp : ContainsAt p u x) (hq : ContainsAt q u y) : ContainsAt (sub p q) u (x-y) := by
  simpa only [sub,sub_eq_add_neg] using add_contains p (neg q) hp (neg_contains q hq)

theorem eval_sound (p : Poly) {I : IntegerInterval.Interval} {u x : ℝ}
    (hu : I.Contains u) (hp : ContainsAt p u x) : (eval p I).Contains x := by
  induction p generalizing x with
  | nil =>
    change x=0 at hp
    simpa only [eval,hp,Int.cast_zero] using IntegerInterval.exact_contains 0
  | cons a p ih =>
    rcases hp with ⟨v,w,hv,hw,rfl⟩
    exact IntegerInterval.add_sound hv (IntegerInterval.mul_sound hu (ih hw))

def dyadic (p : List ℤ) : Poly := p.map IntegerInterval.coefficient

theorem dyadic_contains (p : List ℤ) (u : ℝ) :
    ContainsAt (dyadic p) u (integerPolynomial p u/(IntegerInterval.denominator:ℝ)) := by
  induction p with
  | nil => simp [dyadic,ContainsAt,integerPolynomial]
  | cons a p ih =>
    refine ⟨(a:ℝ)/(IntegerInterval.denominator:ℝ),integerPolynomial p u/(IntegerInterval.denominator:ℝ),
      IntegerInterval.coefficient_contains a,ih,?_⟩
    simp only [integerPolynomial]
    ring

def withError (p : List ℤ) (e : ℚ) : Poly :=
  add (dyadic p) [IntegerInterval.ofDyadic ((DyadicInterval.point 0).inflate e)]

theorem error_contains (p : List ℤ) (e : ℚ) {u x : ℝ}
    (he : |x-integerPolynomial p u/(2:ℝ)^128| ≤ (e:ℝ)) :
    ContainsAt (withError p e) u x := by
  have hz : (DyadicInterval.point 0).Contains (0:ℝ) := by simpa using DyadicInterval.point_sound 0
  have hb := IntegerInterval.of_dyadic_sound (DyadicInterval.inflate_sound hz
    (show |(x-integerPolynomial p u/(2:ℝ)^128)-0| ≤ (e:ℝ) by simpa only [sub_zero] using he))
  have h := add_contains (dyadic p) [IntegerInterval.ofDyadic ((DyadicInterval.point 0).inflate e)]
    (dyadic_contains p u) (constant_contains hb)
  simpa only [withError,IntegerInterval.denominator,Int.cast_pow,Int.cast_ofNat,add_sub_cancel] using h

end IntegerIntervalPolynomial
end Mukanov

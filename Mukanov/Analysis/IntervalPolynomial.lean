import Mukanov.Analysis.IntervalMatrix

/-! Interval polynomials keep all occurrences of the normalized time variable
algebraically correlated before interval evaluation. The coefficient choices
may depend on the evaluation point, permitting proved ODE error enclosures. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mukanov
namespace IntervalPolynomial

abbrev Poly := List DyadicInterval

def ContainsAt : Poly → ℝ → ℝ → Prop
  | [],_,x => x=0
  | a::p,u,x => ∃ v w,a.Contains v ∧ ContainsAt p u w ∧ x=v+u*w

def add : Poly → Poly → Poly
  | [],q => q
  | p,[] => p
  | a::p,b::q => a.radd 128 b :: add p q

def scale (a : DyadicInterval) (p : Poly) : Poly := p.map (fun b => a.rmul 128 b)

def mul : Poly → Poly → Poly
  | [],_ => []
  | a::p,q => add (scale a q) (DyadicInterval.point 0 :: mul p q)

def neg (p : Poly) : Poly := scale (DyadicInterval.point (-1)) p
def sub (p q : Poly) : Poly := add p (neg q)

def eval : Poly → DyadicInterval → DyadicInterval
  | [],_ => DyadicInterval.point 0
  | a::p,I => a.radd 128 (I.rmul 128 (eval p I))

theorem nil_contains (u : ℝ) : ContainsAt [] u 0 := rfl

theorem constant_contains {I : DyadicInterval} {u x : ℝ} (h : I.Contains x) :
    ContainsAt [I] u x := ⟨x,0,h,rfl,by ring⟩

theorem tail_contains {p : Poly} {u x : ℝ} (h : ContainsAt p u x) :
    ContainsAt (DyadicInterval.point 0::p) u (u*x) :=
  ⟨0,x,by simpa using DyadicInterval.point_sound 0,h,by ring⟩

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
      exact ⟨v+s,w+t,DyadicInterval.radd_sound 128 hv hs,ih q hw ht,by ring⟩

theorem scale_contains (a : DyadicInterval) (p : Poly) {u x y : ℝ}
    (ha : a.Contains x) (hp : ContainsAt p u y) : ContainsAt (scale a p) u (x*y) := by
  induction p generalizing y with
  | nil =>
    change y=0 at hp
    simpa only [scale,List.map_nil,ContainsAt,hp,mul_zero]
  | cons b p ih =>
    rcases hp with ⟨v,w,hv,hw,rfl⟩
    exact ⟨x*v,x*w,DyadicInterval.rmul_sound 128 ha hv,ih hw,by ring⟩

theorem mul_contains (p q : Poly) {u x y : ℝ}
    (hp : ContainsAt p u x) (hq : ContainsAt q u y) : ContainsAt (mul p q) u (x*y) := by
  induction p generalizing x with
  | nil =>
    change x=0 at hp
    simpa only [mul,ContainsAt,hp,zero_mul]
  | cons a p ih =>
    rcases hp with ⟨v,w,hv,hw,rfl⟩
    have h := add_contains (scale a q) (DyadicInterval.point 0::mul p q)
      (scale_contains a q hv hq) (tail_contains (ih hw))
    have he : v*y+u*(w*y)=(v+u*w)*y := by ring
    simpa only [mul,he] using h

theorem neg_contains (p : Poly) {u x : ℝ} (h : ContainsAt p u x) :
    ContainsAt (neg p) u (-x) := by
  have ha : (DyadicInterval.point (-1)).Contains (-1:ℝ) := by
    simpa only [Rat.cast_neg,Rat.cast_one] using DyadicInterval.point_sound (-1)
  simpa only [neg,neg_one_mul] using scale_contains _ p ha h

theorem sub_contains (p q : Poly) {u x y : ℝ}
    (hp : ContainsAt p u x) (hq : ContainsAt q u y) : ContainsAt (sub p q) u (x-y) := by
  simpa only [sub,sub_eq_add_neg] using add_contains p (neg q) hp (neg_contains q hq)

theorem eval_sound (p : Poly) {I : DyadicInterval} {u x : ℝ}
    (hu : I.Contains u) (hp : ContainsAt p u x) : (eval p I).Contains x := by
  induction p generalizing x with
  | nil =>
    change x=0 at hp
    simpa only [eval,hp,Rat.cast_zero] using DyadicInterval.point_sound 0
  | cons a p ih =>
    rcases hp with ⟨v,w,hv,hw,rfl⟩
    exact DyadicInterval.radd_sound 128 hv (DyadicInterval.rmul_sound 128 hu (ih hw))

def dyadic (p : List ℤ) : Poly := p.map (fun a => DyadicInterval.point ((a:ℚ)/2^128))

theorem dyadic_contains (p : List ℤ) (u : ℝ) :
    ContainsAt (dyadic p) u (integerPolynomial p u/(2:ℝ)^128) := by
  induction p with
  | nil => simp [dyadic,ContainsAt,integerPolynomial]
  | cons a p ih =>
    refine ⟨(a:ℝ)/(2:ℝ)^128,integerPolynomial p u/(2:ℝ)^128,?_,ih,?_⟩
    · constructor <;> norm_num [DyadicInterval.point]
    · simp only [integerPolynomial]
      ring

def withError (p : List ℤ) (e : ℚ) : Poly :=
  add (dyadic p) [(DyadicInterval.point 0).inflate e]

theorem error_contains (p : List ℤ) (e : ℚ) {u x : ℝ}
    (he : |x-integerPolynomial p u/(2:ℝ)^128| ≤ (e:ℝ)) :
    ContainsAt (withError p e) u x := by
  have hz : (DyadicInterval.point 0).Contains (0:ℝ) := by simpa using DyadicInterval.point_sound 0
  have hb := DyadicInterval.inflate_sound hz
    (show |(x-integerPolynomial p u/(2:ℝ)^128)-0| ≤ (e:ℝ) by simpa only [sub_zero] using he)
  have h := add_contains (dyadic p) [(DyadicInterval.point 0).inflate e]
    (dyadic_contains p u) (constant_contains hb)
  simpa only [withError,add_sub_cancel] using h

end IntervalPolynomial
end Mukanov

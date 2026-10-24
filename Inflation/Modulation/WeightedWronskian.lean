import Inflation.Modulation.EndpointWronskian

/-! Conserved weighted Wronskians and initial-value uniqueness on an open
interval. The proof applies directly to the constructed endpoint basis. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Modulation
open Set Filter Topology

structure SecondOrderCurve where
  value : ℝ → ℂ
  first : ℝ → ℂ
  second : ℝ → ℂ

def SecondOrderCurve.Solves (f : SecondOrderCurve) (A B C : ℝ → ℂ) (I : Set ℝ) : Prop :=
  ∀ x ∈ I,HasDerivAt f.value (f.first x) x ∧ HasDerivAt f.first (f.second x) x ∧
    A x*f.second x+B x*f.first x+C x*f.value x=0

def SecondOrderCurve.add (f g : SecondOrderCurve) : SecondOrderCurve :=
  ⟨fun x => f.value x+g.value x,fun x => f.first x+g.first x,fun x => f.second x+g.second x⟩

def SecondOrderCurve.scale (c : ℂ) (f : SecondOrderCurve) : SecondOrderCurve :=
  ⟨fun x => c*f.value x,fun x => c*f.first x,fun x => c*f.second x⟩

theorem SecondOrderCurve.solves_add {f g : SecondOrderCurve} {A B C : ℝ → ℂ} {I : Set ℝ}
    (hf : f.Solves A B C I) (hg : g.Solves A B C I) :
    (f.add g).Solves A B C I := by
  intro x hx
  refine ⟨(hf x hx).1.add (hg x hx).1,(hf x hx).2.1.add (hg x hx).2.1,?_⟩
  dsimp [SecondOrderCurve.add]
  linear_combination (hf x hx).2.2+(hg x hx).2.2

theorem SecondOrderCurve.solves_scale {f : SecondOrderCurve} {A B C : ℝ → ℂ} {I : Set ℝ}
    (hf : f.Solves A B C I) (c : ℂ) :
    (f.scale c).Solves A B C I := by
  intro x hx
  refine ⟨(hf x hx).1.const_mul c,(hf x hx).2.1.const_mul c,?_⟩
  dsimp [SecondOrderCurve.scale]
  linear_combination c*(hf x hx).2.2

def weightedWronskian (A : ℝ → ℂ) (f g : SecondOrderCurve) (x : ℝ) : ℂ :=
  A x*(f.value x*g.first x-f.first x*g.value x)

theorem weightedWronskian_hasDerivAt (A B C : ℝ → ℂ) (f g : SecondOrderCurve)
    (x : ℝ) (hA : HasDerivAt A (B x) x)
    (hf : HasDerivAt f.value (f.first x) x ∧ HasDerivAt f.first (f.second x) x ∧
      A x*f.second x+B x*f.first x+C x*f.value x=0)
    (hg : HasDerivAt g.value (g.first x) x ∧ HasDerivAt g.first (g.second x) x ∧
      A x*g.second x+B x*g.first x+C x*g.value x=0) :
    HasDerivAt (weightedWronskian A f g) 0 x := by
  have hd := hA.mul ((hf.1.mul hg.2.1).sub (hf.2.1.mul hg.1))
  convert! hd using 1
  simp only [Pi.mul_apply,Pi.sub_apply]
  linear_combination (g.value x)*hf.2.2-(f.value x)*hg.2.2

theorem weightedWronskian_constant (A B C : ℝ → ℂ) (f g : SecondOrderCurve)
    (a b : ℝ) (hA : ∀ x ∈ Ioo a b,HasDerivAt A (B x) x)
    (hf : f.Solves A B C (Ioo a b)) (hg : g.Solves A B C (Ioo a b))
    (x y : ℝ) (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) :
    weightedWronskian A f g x=weightedWronskian A f g y := by
  have hd := fun t ht => weightedWronskian_hasDerivAt A B C f g t (hA t ht) (hf t ht) (hg t ht)
  exact isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo a b).isPreconnected
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hd t ht).deriv) hx hy

/-- A proved nonzero basis Wronskian gives uniqueness for all solutions of
this same second-order equation throughout its connected physical domain. -/
theorem second_order_unique_from_basis (A B C : ℝ → ℂ) (u v f g : SecondOrderCurve)
    (a b x0 : ℝ) (hx0 : x0 ∈ Ioo a b)
    (hA : ∀ x ∈ Ioo a b,HasDerivAt A (B x) x)
    (hu : u.Solves A B C (Ioo a b)) (hv : v.Solves A B C (Ioo a b))
    (hf : f.Solves A B C (Ioo a b)) (hg : g.Solves A B C (Ioo a b))
    (hW : ∀ x ∈ Ioo a b,weightedWronskian A u v x ≠ 0)
    (h0 : f.value x0=g.value x0) (h1 : f.first x0=g.first x0) :
    ∀ x ∈ Ioo a b,f.value x=g.value x ∧ f.first x=g.first x := by
  intro x hx
  have hfu := weightedWronskian_constant A B C f u a b hA hf hu x x0 hx hx0
  have hgu := weightedWronskian_constant A B C g u a b hA hg hu x x0 hx hx0
  have hfv := weightedWronskian_constant A B C f v a b hA hf hv x x0 hx hx0
  have hgv := weightedWronskian_constant A B C g v a b hA hg hv x x0 hx hx0
  have heu : weightedWronskian A f u x=weightedWronskian A g u x := by
    rw [hfu,hgu]
    simp only [weightedWronskian,h0,h1]
  have hev : weightedWronskian A f v x=weightedWronskian A g v x := by
    rw [hfv,hgv]
    simp only [weightedWronskian,h0,h1]
  have hval : (f.value x-g.value x)*weightedWronskian A u v x=0 := by
    dsimp [weightedWronskian] at *
    linear_combination (u.value x)*hev-(v.value x)*heu
  have hder : (f.first x-g.first x)*weightedWronskian A u v x=0 := by
    dsimp [weightedWronskian] at *
    linear_combination (u.first x)*hev-(v.first x)*heu
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hval).resolve_right (hW x hx)),
    sub_eq_zero.mp ((mul_eq_zero.mp hder).resolve_right (hW x hx))⟩

end Inflation.Modulation

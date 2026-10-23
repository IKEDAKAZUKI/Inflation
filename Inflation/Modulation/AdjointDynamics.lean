import Inflation.Modulation.AdjointReduction

/-! Actual derivative and conserved-pairing statements behind E3 and E15.
The source derivatives and coefficient domains are explicit. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Modulation
open Filter Topology Set

theorem reconstructed_adjoint_hasDerivAt
    (a a1 d d1 : ℝ → ℝ) (x r m a2 d2 : ℝ) (hx : x ≠ 0)
    (ha : HasDerivAt a (a1 x) x) (ha1 : HasDerivAt a1 a2 x)
    (hd : HasDerivAt d (d1 x) x) (hd1 : HasDerivAt d1 d2 x)
    (haODE : a2+a x+r/x*d x=0)
    (hdODE : d2+(1+(physicalMassSq r m-2)/x^2)*d x+r/x*a x=0) :
    HasDerivAt (fun t => packRow (a t) (a t/t-a1 t) (d1 t+d t/t) (d t))
      (adjointAction x r m (packRow (a x) (a x/x-a1 x) (d1 x+d x/x) (d x))) x := by
  have hb := (ha.div (hasDerivAt_id x) hx).sub ha1
  have hc := hd1.add (hd.div (hasDerivAt_id x) hx)
  have hbval : (a1 x*x-a x*1)/x^2-a2=a1 x/x-a x/x^2-a2 := by field_simp <;> ring
  have hcval : d2+(d1 x*x-d x*1)/x^2=d2+d1 x/x-d x/x^2 := by field_simp <;> ring
  simp only [id_eq] at hb hc
  rw [hbval] at hb
  rw [hcval] at hc
  rw [adjoint_pair_reconstruction x r m (a x) (a1 x) a2 (d x) (d1 x) d2 hx haODE hdODE]
  apply hasDerivAt_pi.2
  rintro ⟨i,j⟩
  fin_cases i <;> fin_cases j
  · exact ha
  · exact hb
  · exact hc
  · exact hd

def rowPairing (w v : Phase → ℝ) : ℝ := ∑ i : Phase,w i*v i

/-- The adjoint and forward equations preserve their scalar pairing. -/
theorem adjoint_pairing_hasDerivAt (w v : ℝ → Phase → ℝ) (x r m : ℝ)
    (hw : HasDerivAt w (adjointAction x r m (w x)) x)
    (hv : HasDerivAt v ((msGenerator x r (physicalMassSq r m)).mulVec (v x)) x) :
    HasDerivAt (fun t => rowPairing (w t) (v t)) 0 x := by
  have h := HasDerivAt.sum (u := Finset.univ)
    (fun i _ => ((hasDerivAt_pi.1 hw) i).mul ((hasDerivAt_pi.1 hv) i))
  have hz : (∑ i : Phase,(adjointAction x r m (w x) i*v x i+
      w x i*(msGenerator x r (physicalMassSq r m)).mulVec (v x) i))=0 := by
    simp [adjointAction,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Fin.sum_univ_two]
    ring
  rw [hz] at h
  simpa only [rowPairing,Finset.sum_apply,Pi.mul_apply] using! h

theorem adjoint_pairing_constant (w v : ℝ → Phase → ℝ) (r m : ℝ)
    (hw : ∀ x>0,HasDerivAt w (adjointAction x r m (w x)) x)
    (hv : ∀ x>0,HasDerivAt v ((msGenerator x r (physicalMassSq r m)).mulVec (v x)) x)
    (x y : ℝ) (hx : 0<x) (hy : 0<y) : rowPairing (w x) (v x)=rowPairing (w y) (v y) := by
  have hd (t : ℝ) (ht : 0<t) := adjoint_pairing_hasDerivAt w v t r m (hw t ht) (hv t ht)
  exact isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi (0:ℝ)).isPreconnected
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hd t ht).deriv) hx hy

end Inflation.Modulation

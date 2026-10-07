import Mukanov.Analysis.L1InitialValue

/-! Continuous original coefficients upgrade the already constructed locally
AC solution to an everywhere classical ODE on the physical open domain. The
locally-L1 existence theorem itself retains its weaker original hypotheses. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mukanov
open MeasureTheory Set Filter Topology
open scoped Matrix.Norms.L2Operator

theorem ac_matrix_fundamental_integral {F g : ℝ → Mat4}
    (hF : LocallyACMatrixOnIoi F 0)
    (hd : ∀ᵐ x,0<x → HasDerivAt F (g x) x)
    (hg : ContinuousOn g (Ioi (0:ℝ))) {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    F b=F a+∫ x in a..b,g x := by
  have hi {u v : ℝ} (hu : 0<u) (hv : 0<v) : IntervalIntegrable g volume u v :=
    (hg.mono (fun x hx => positive_of_mem_uIcc hu hv hx)).intervalIntegrable
  have hP (x : ℝ) (hx : 0<x) : HasDerivAt (fun y => ∫ u in a..y,g u) (g x) x :=
    intervalIntegral.integral_hasDerivAt_right (hi ha hx)
      (hg.stronglyMeasurableAtFilter isOpen_Ioi x hx)
      (hg.continuousAt (Ioi_mem_nhds hx))
  have hAC := (hF a b ha hb).fun_sub (matrixIntervalPrimitive_ac (hi ha hb))
  have hd0 : ∀ᵐ x,x ∈ uIcc a b → HasDerivAt (fun y => F y-∫ u in a..y,g u) 0 x := by
    filter_upwards [hd] with x hx
    intro hm
    have hxp := positive_of_mem_uIcc ha hb hm
    change HasDerivAt (F-(fun y => ∫ u in a..y,g u)) (0:Mat4) x
    convert! (hx hxp).sub (hP x hxp) using 1 <;> simp only [sub_self]
  obtain ⟨C,hC⟩ := hAC.const_of_ae_hasDerivAt_zero hd0
  have he := (hC b right_mem_uIcc).trans (hC a left_mem_uIcc).symm
  simp only [intervalIntegral.integral_same,sub_zero] at he
  calc
    F b = (F b-∫ x in a..b,g x)+∫ x in a..b,g x := by abel
    _ = _ := by rw [he]

theorem ac_matrix_classical_of_continuous_rhs {F g : ℝ → Mat4}
    (hF : LocallyACMatrixOnIoi F 0)
    (hd : ∀ᵐ x,0<x → HasDerivAt F (g x) x)
    (hg : ContinuousOn g (Ioi (0:ℝ))) {x : ℝ} (hx : 0<x) :
    HasDerivAt F (g x) x := by
  have hP := intervalIntegral.integral_hasDerivAt_right (a := x) (b := x)
    (by simp : IntervalIntegrable g volume x x)
    (hg.stronglyMeasurableAtFilter isOpen_Ioi x hx)
    (hg.continuousAt (Ioi_mem_nhds hx))
  have he : HasDerivAt (fun y => F x+∫ u in x..y,g u) (g x) x := by
    change HasDerivAt ((fun _ : ℝ => F x)+(fun y => ∫ u in x..y,g u)) (g x) x
    convert! (hasDerivAt_const x (F x)).add hP using 1 <;> simp only [zero_add]
  apply he.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hx] with y hy
  exact ac_matrix_fundamental_integral hF hd hg hx hy

theorem hamiltonianIVP_classical (K : ℝ → Mat4) (a : ℝ) (ha : 0<a)
    (hKloc : ∀ b>0,∀ c>0,IntervalIntegrable K volume b c)
    (hK : ∀ᵐ t,0<t → (K t).transpose*omega4+omega4*K t=0)
    (hc : ContinuousOn K (Ioi (0:ℝ))) {x : ℝ} (hx : 0<x) :
    HasDerivAt (hamiltonianIVP K a ha hKloc hK)
      (K x*hamiltonianIVP K a ha hKloc hK x) x := by
  have h := hamiltonianIVP_spec K a ha hKloc hK
  exact ac_matrix_classical_of_continuous_rhs h.2.1 h.2.2.1
    (hc.mul (locallyACMatrix_continuousOn h.2.1)) hx

end Mukanov

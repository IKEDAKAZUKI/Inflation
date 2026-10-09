import Mukanov.QSI.RegularizedBessel
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

namespace Mukanov

/-- Constant bilinear invariant of canonical regularized Bessel series. -/
theorem real0F1_wronskian_invariant (nu x : ℝ) :
    real0F1 nu x*real0F1 (1-nu) x-x*real0F1 (nu+1) x*real0F1 (2-nu) x =
      (Real.Gamma nu)⁻¹*(Real.Gamma (1-nu))⁻¹ := by
  let G := fun y => real0F1 nu y*real0F1 (1-nu) y-y*real0F1 (nu+1) y*real0F1 (2-nu) y
  have hd (y : ℝ) : HasDerivAt G 0 y := by
    have h := ((real0F1_hasDerivAt nu y).mul (real0F1_hasDerivAt (1-nu) y)).sub
      (((hasDerivAt_id y).mul (real0F1_hasDerivAt (nu+1) y)).mul (real0F1_hasDerivAt (2-nu) y))
    have he1 : (1-nu)+1=2-nu := by ring
    have he2 : (2-nu)+1=3-nu := by ring
    have he3 : (nu+1)+1=nu+2 := by ring
    simp only [he1,he2,he3] at h
    convert! h using 1
    have h1 := real0F1_contiguous nu y
    have h2 := real0F1_contiguous (1-nu) y
    simp only [he1,show (1-nu)+2=3-nu by ring] at h2
    simp only [id_eq,Pi.mul_apply]
    rw [h1,h2]
    ring
  have he : G x=G 0 := isOpen_univ.is_const_of_deriv_eq_zero
    (convex_univ : Convex ℝ (Set.univ : Set ℝ)).isPreconnected
    (fun y _ => (hd y).differentiableAt.differentiableWithinAt)
    (fun y _ => (hd y).deriv) (Set.mem_univ x) (Set.mem_univ 0)
  simpa [G] using he

/-- Canonical real Bessel J from the actual convergent regularized 0F1 series.
The positive-argument domain is used in subsequent identities. -/
noncomputable def qsiBesselJ (nu z : ℝ) : ℝ := (z/2)^nu*real0F1 (nu+1) (-z^2/4)

/-- Local noninteger-order Y. This definition is used only with sin(pi nu)
nonzero, never advertised as the integer-order continuation. -/
noncomputable def qsiBesselYNoninteger (nu z : ℝ) : ℝ :=
  (Real.cos (Real.pi*nu)*qsiBesselJ nu z-qsiBesselJ (-nu) z)/Real.sin (Real.pi*nu)

/-- Cross-order Wronskian, derived from the series and actual Gamma reflection. -/
theorem qsiBesselJ_cross_order (nu : ℝ) {z : ℝ} (hz : 0 < z) :
    z*(qsiBesselJ nu z*qsiBesselJ (1-nu) z+qsiBesselJ (-nu) z*qsiBesselJ (nu-1) z) =
      2*Real.sin (Real.pi*nu)/Real.pi := by
  have hp : 0 < z/2 := by positivity
  have h1 : (z/2)^nu*(z/2)^(1-nu)=z/2 := by
    rw [← Real.rpow_add hp]
    simp
  have h2 : (z/2)^(-nu)*(z/2)^(nu-1)=(z/2)⁻¹ := by
    rw [← Real.rpow_add hp,show -nu+(nu-1)=(-1:ℝ) by ring,Real.rpow_neg_one]
  have he := real0F1_wronskian_invariant nu (-z^2/4)
  have hg : (Real.Gamma nu)⁻¹*(Real.Gamma (1-nu))⁻¹ = Real.sin (Real.pi*nu)/Real.pi := by
    rw [← mul_inv,Real.Gamma_mul_Gamma_one_sub,inv_div]
  rw [hg] at he
  unfold qsiBesselJ
  simp only [show 1-nu+1=2-nu by ring,show -nu+1=1-nu by ring,
    show nu-1+1=nu by ring]
  calc
    _ = z*((z/2)^nu*(z/2)^(1-nu)*real0F1 (nu+1) (-z^2/4)*real0F1 (2-nu) (-z^2/4)+
        (z/2)^(-nu)*(z/2)^(nu-1)*real0F1 (1-nu) (-z^2/4)*real0F1 nu (-z^2/4)) := by ring
    _ = 2*(real0F1 nu (-z^2/4)*real0F1 (1-nu) (-z^2/4)-
        (-z^2/4)*real0F1 (nu+1) (-z^2/4)*real0F1 (2-nu) (-z^2/4)) := by
      rw [h1,h2]
      field_simp
      <;> ring
    _ = _ := by rw [he]; ring

/-- The sign matches the original momentum convention. -/
theorem qsiBessel_cross_wronskian {nu z : ℝ} (hz : 0 < z)
    (hs : Real.sin (Real.pi*nu) ≠ 0) :
    z*(qsiBesselJ nu z*qsiBesselYNoninteger (nu-1) z-
      qsiBesselYNoninteger nu z*qsiBesselJ (nu-1) z)=2/Real.pi := by
  have hsin : Real.sin (Real.pi*(nu-1))= -Real.sin (Real.pi*nu) := by
    rw [mul_sub, mul_one,Real.sin_sub_pi]
  have hcos : Real.cos (Real.pi*(nu-1))= -Real.cos (Real.pi*nu) := by
    rw [mul_sub,mul_one,Real.cos_sub_pi]
  have hcross := (eq_div_iff Real.pi_ne_zero).mp (qsiBesselJ_cross_order nu hz)
  unfold qsiBesselYNoninteger
  rw [hsin,hcos,show -(nu-1)=1-nu by ring]
  field_simp
  nlinarith only [hcross]

end Mukanov

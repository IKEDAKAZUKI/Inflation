import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! Integrable complex Gaussian weights on the literal real coordinate plane.
These identities are used for a weak/strong-vector Weyl integral; they do not
assert Bochner measurability of the displacement in operator norm. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open MeasureTheory
open scoped ComplexConjugate

def planeAmplitude (p : ℝ × ℝ) : ℂ := (p.1 : ℂ) + (p.2 : ℂ) * Complex.I

def planeGaussian (b : ℝ) (u v d : ℂ) (p : ℝ × ℝ) : ℂ :=
  Complex.exp (-(b : ℂ) * star (planeAmplitude p) * planeAmplitude p +
    u * planeAmplitude p + v * star (planeAmplitude p) + d)

lemma plane_gaussian_factor (b : ℝ) (u v d : ℂ) (p : ℝ × ℝ) :
    planeGaussian b u v d p = Complex.exp d *
      (Complex.exp (-(b : ℂ) * (p.1 : ℂ)^2 + (u+v)*(p.1 : ℂ)) *
       Complex.exp (-(b : ℂ) * (p.2 : ℂ)^2 + (Complex.I*(u-v))*(p.2 : ℂ))) := by
  simp only [planeGaussian, planeAmplitude, ← Complex.exp_add,
    star_add, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Absolute integrability includes arbitrary complex linear terms. -/
theorem plane_gaussian_integrable (b : ℝ) (hb : 0 < b) (u v d : ℂ) :
    Integrable (planeGaussian b u v d) := by
  have hx := integrable_cexp_quadratic (b := (b : ℂ)) (by simpa using hb) (u+v) 0
  have hy := integrable_cexp_quadratic (b := (b : ℂ)) (by simpa using hb) (Complex.I*(u-v)) 0
  have h := (hx.mul_prod hy).const_mul (Complex.exp d)
  change Integrable (fun p : ℝ × ℝ => planeGaussian b u v d p) (volume.prod volume)
  simp_rw [plane_gaussian_factor]
  simpa only [add_zero] using h

lemma gaussian_linear_integral (b : ℝ) (hb : 0 < b) (c : ℂ) :
    (∫ x : ℝ, Complex.exp (-(b : ℂ) * (x : ℂ)^2 + c*(x : ℂ))) =
      ((Real.pi : ℂ) / (b : ℂ))^(1/2 : ℂ) *
        Complex.exp (c^2 / (4*(b : ℂ))) := by
  have h := integral_cexp_quadratic (b := -(b : ℂ)) (by simpa using hb) c 0
  simpa [mul_neg, div_neg] using h

/-- The full complex two-variable Gaussian integral, not a finite truncation. -/
theorem plane_gaussian_integral (b : ℝ) (hb : 0 < b) (u v d : ℂ) :
    (∫ p : ℝ × ℝ, planeGaussian b u v d p) =
      ((Real.pi : ℂ)/(b : ℂ)) * Complex.exp (d + u*v/(b : ℂ)) := by
  let r : ℂ := ((Real.pi : ℂ)/(b : ℂ))^(1/2 : ℂ)
  have hr : r*r = (Real.pi : ℂ)/(b : ℂ) := by
    dsimp [r]
    rw [← sq, ← integral_gaussian_complex (b := (b : ℂ)) (by simpa using hb)]
    exact integral_gaussian_sq_complex (b := (b : ℂ)) (by simpa using hb)
  have hb0 : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  change (∫ p : ℝ × ℝ, planeGaussian b u v d p ∂(volume.prod volume)) = _
  simp_rw [plane_gaussian_factor]
  rw [integral_const_mul]
  rw [integral_prod_mul
    (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (fun x : ℝ => Complex.exp (-(b : ℂ)*(x : ℂ)^2 + (u+v)*(x : ℂ)))
    (fun y : ℝ => Complex.exp (-(b : ℂ)*(y : ℂ)^2 + (Complex.I*(u-v))*(y : ℂ)))]
  rw [gaussian_linear_integral b hb, gaussian_linear_integral b hb]
  change Complex.exp d * ((r * Complex.exp ((u+v)^2/(4*(b : ℂ)))) *
    (r * Complex.exp ((Complex.I*(u-v))^2/(4*(b : ℂ))))) = _
  calc
    _ = (r*r) * Complex.exp (d + (u+v)^2/(4*(b : ℂ)) +
        (Complex.I*(u-v))^2/(4*(b : ℂ))) := by
      simp only [Complex.exp_add]
      ring
    _ = _ := by
      rw [hr]
      congr 2
      field_simp
      ring_nf
      simp only [Complex.I_sq]
      ring

end Inflation.Bosonic

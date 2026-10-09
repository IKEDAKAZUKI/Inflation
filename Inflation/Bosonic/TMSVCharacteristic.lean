import Inflation.Bosonic.TMSVGaussianIntegral
import Inflation.Bosonic.JointCharacteristic

/-! The closed Gaussian characteristic of the ORIGINAL TMSV density.
The full Hilbert-valued integral is evaluated before passing to the bounded
trace pairing. No Gaussianity or output covariance is an input premise. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace MeasureTheory
open FockTraceClass

/-- The actual product displacement on the original two-mode Hilbert space. -/
def jointDisplacement (a b : ℂ) : FockOperator (ℕ × ℕ) :=
  fockTensorOperator (displacement a) (displacement b)

lemma joint_displacement_exponential (a b u v : ℂ) :
    jointDisplacement a b (jointExponential (u, v)) =
      (displacementMultiplier a u * displacementMultiplier b v) •
        jointExponential (u + a, v + b) := by
  rw [jointDisplacement, jointExponential, fock_tensor_product,
    displacement_exponential, displacement_exponential]
  simp only [displacedExponential, fock_product_smul_left,
    fock_product_smul_right, smul_smul, jointExponential, mul_comm]

lemma tmsv_inner_displaced_integrand (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam < 1)
    (a b : ℂ) (p : ℝ × ℝ) :
    inner ℂ (schmidtVector (tmsvCoefficient lam))
      (jointDisplacement a b (tmsvCoherentIntegrand lam p)) =
    (Real.sqrt (1 - lam ^ 2) : ℂ) *
      planeGaussian (1 - lam ^ 2)
        (-star a + (lam : ℂ) * b)
        (-(lam : ℂ) * star b + (lam : ℂ) ^ 2 * a)
        (-star a * a / 2 - star b * b / 2 + (lam : ℂ) * a * b) p := by
  simp only [tmsvCoherentIntegrand, map_smul, inner_smul_right,
    joint_displacement_exponential, tmsv_inner_joint_exponential lam h0 h1,
    displacementMultiplier, planeGaussian, zero_mul, add_zero,
    Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow]
  calc
    _ = (Real.sqrt (1 - lam ^ 2) : ℂ) *
        Complex.exp (-star (planeAmplitude p) * planeAmplitude p +
          (-star a * a / 2 - star a * planeAmplitude p) +
          (-star b * b / 2 - star b * ((lam : ℂ) * star (planeAmplitude p))) +
          (lam : ℂ) * (planeAmplitude p + a) *
            ((lam : ℂ) * star (planeAmplitude p) + b)) := by
      simp only [Complex.ofReal_one, one_mul, neg_mul, Complex.exp_add]
      ring
    _ = _ := by
      congr 2
      ring

/-- This homogeneous real-quadratic expression uses displacement amplitudes. -/
def tmsvDisplacementExponent (lam : ℝ) (a b : ℂ) : ℂ :=
  -(1 + (lam : ℂ) ^ 2) * (star a * a + star b * b) /
      (2 * (1 - (lam : ℂ) ^ 2)) +
    (lam : ℂ) * (a * b + star a * star b) / (1 - (lam : ℂ) ^ 2)

/-- An actual infinite-dimensional expectation, evaluated by an L1 Gaussian integral. -/
theorem tmsv_joint_displacement_expectation (lam : ℝ)
    (h0 : 0 ≤ lam) (h1 : lam < 1) (a b : ℂ) :
    inner ℂ (schmidtVector (tmsvCoefficient lam))
      (jointDisplacement a b (schmidtVector (tmsvCoefficient lam))) =
      Complex.exp (tmsvDisplacementExponent lam a b) := by
  let psi := schmidtVector (tmsvCoefficient lam)
  let L := (innerSL ℂ psi).comp (jointDisplacement a b)
  have hi : L (∫ p : ℝ × ℝ, tmsvCoherentIntegrand lam p) =
      (Real.sqrt (1 - lam ^ 2) : ℂ) *
        ((Real.pi : ℂ) / ((1 - lam ^ 2 : ℝ) : ℂ) *
          Complex.exp (-star a * a / 2 - star b * b / 2 + (lam : ℂ) * a * b +
            (-star a + (lam : ℂ) * b) *
              (-(lam : ℂ) * star b + (lam : ℂ) ^ 2 * a) /
                ((1 - lam ^ 2 : ℝ) : ℂ))) := by
    rw [← L.integral_comp_comm (tmsv_coherent_integrand_integrable lam h0 h1)]
    change (∫ p : ℝ × ℝ, inner ℂ psi
      (jointDisplacement a b (tmsvCoherentIntegrand lam p))) = _
    simp only [psi, tmsv_inner_displaced_integrand lam h0 h1]
    rw [integral_const_mul, plane_gaussian_integral (1 - lam ^ 2)
      (tmsv_gaussian_width_pos lam h0 h1)]
  have hw : ((1 - lam ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (tmsv_gaussian_width_pos lam h0 h1).ne'
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hs : (Real.sqrt (1 - lam ^ 2) : ℂ) ^ 2 = ((1 - lam ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast Real.sq_sqrt (tmsv_gaussian_width_pos lam h0 h1).le
  have hexp : -star a * a / 2 - star b * b / 2 + (lam : ℂ) * a * b +
        (-star a + (lam : ℂ) * b) *
          (-(lam : ℂ) * star b + (lam : ℂ) ^ 2 * a) /
            ((1 - lam ^ 2 : ℝ) : ℂ) = tmsvDisplacementExponent lam a b := by
    simp only [tmsvDisplacementExponent, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_pow] at *
    field_simp
    ring
  change L psi = _
  rw [show psi = (Real.sqrt (1 - lam ^ 2) / Real.pi : ℂ) •
      (∫ p : ℝ × ℝ, tmsvCoherentIntegrand lam p) from
        (tmsv_coherent_integral lam h0 h1).symm]
  rw [map_smul, smul_eq_mul, hi, hexp]
  field_simp
  exact hs

/-- The literal characteristic function of the existing source density operator. -/
theorem source_tmsv_joint_characteristic (n : ℝ) (hn : 0 < n) (xi zeta : WeylSpace) :
    fockTrace ((sourceTMSV n hn).operator *
      fockTensorOperator (weyl xi) (weyl zeta)) =
      Complex.exp (tmsvDisplacementExponent (tmsvParameter n)
        (weylAmplitude xi) (weylAmplitude zeta)) := by
  have hr := tmsv_parameter_range hn
  change fockTrace ((rankOne ℂ _ _).comp
    (fockTensorOperator (weyl xi) (weyl zeta))) = _
  rw [rankOne_comp, fock_rank_one_trace, ContinuousLinearMap.adjoint_inner_left]
  exact tmsv_joint_displacement_expectation (tmsvParameter n) hr.1.le hr.2 _ _

end Inflation.Bosonic

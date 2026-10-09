import Inflation.Bosonic.Displacement
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Strong derivatives of the actual coefficient exponential vectors.

The norm remainder is proved first, so no termwise differentiation of an
uncontrolled Hilbert series or weak-to-strong implication is used.  Translation
by the already constructed displacement transports the derivative at zero to
every complex amplitude.  This module does not assume a ladder-operator domain.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace

/-- The squared Hilbert remainder after the vacuum and one-photon terms. -/
theorem exponential_vector_first_remainder_sq (z : ℂ) :
    ‖exponentialVector z - (ket 0 : FockSpace ℕ) - z • ket 1‖ ^ 2 =
      Real.exp (‖z‖ ^ 2) - 1 - ‖z‖ ^ 2 := by
  rw [@norm_sub_sq ℂ, @norm_sub_sq ℂ]
  simp [exponential_vector_norm_sq, norm_smul, inner_sub_left,
    inner_smul_right, inner_ket, exponentialCoefficient,
    Complex.mul_conj, Complex.normSq_eq_norm_sq]
  <;> norm_cast
  <;> ring

/-- A quantitative Hilbert-norm remainder, valid including zero. -/
theorem exponential_vector_first_remainder_le (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖exponentialVector z - (ket 0 : FockSpace ℕ) - z • ket 1‖ ≤ ‖z‖ ^ 2 := by
  have hz2 : ‖(‖z‖ ^ 2 : ℝ)‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [norm_nonneg z]
  have he := Real.norm_exp_sub_one_sub_id_le hz2
  have hsq := exponential_vector_first_remainder_sq z
  have hbound : Real.exp (‖z‖ ^ 2) - 1 - ‖z‖ ^ 2 ≤ (‖z‖ ^ 2) ^ 2 := by
    calc
      _ ≤ ‖Real.exp (‖z‖ ^ 2) - 1 - ‖z‖ ^ 2‖ := by
        simpa only [Real.norm_eq_abs] using le_abs_self (Real.exp (‖z‖ ^ 2) - 1 - ‖z‖ ^ 2)
      _ ≤ (‖z‖ ^ 2) ^ 2 := by simpa using he
  nlinarith [norm_nonneg (exponentialVector z - (ket 0 : FockSpace ℕ) - z • ket 1),
    sq_nonneg ‖z‖]

/-- A strong complex derivative, not merely coordinatewise differentiability. -/
theorem exponential_vector_hasDerivAt_zero :
    HasDerivAt exponentialVector (ket 1 : FockSpace ℕ) (0 : ℂ) := by
  rw [hasDerivAt_iff_tendsto]
  simp only [sub_zero, exponential_vector_zero]
  have hsmall : ∀ᶠ z : ℂ in 𝓝 0, ‖z‖ ≤ 1 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1)] with z hz
    exact le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hz)
  apply squeeze_zero' (Eventually.of_forall fun _ => mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
    (norm_nonneg _)) _ (by simpa using (continuous_norm.tendsto (0 : ℂ)))
  filter_upwards [hsmall] with z hz
  calc
    ‖z‖⁻¹ * ‖exponentialVector z - ket 0 - z • ket 1‖ ≤ ‖z‖⁻¹ * ‖z‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (exponential_vector_first_remainder_le z hz)
        (inv_nonneg.mpr (norm_nonneg _))
    _ ≤ ‖z‖ := by
      by_cases h : ‖z‖ = 0
      · simp [h]
      · rw [pow_two, ← mul_assoc, inv_mul_cancel₀ h, one_mul]

/-- The derivative is an actual square-summable vector, constructed without a
formal infinite creation series. -/
def exponentialDerivative (z : ℂ) : FockSpace ℕ :=
  Complex.exp (star z * z / 2) • displacement z (ket 1) +
    star z • exponentialVector z

/-- Translation identity using the SAME bounded displacement as the Weyl law. -/
theorem exponential_vector_translate (z h : ℂ) :
    exponentialVector (z + h) =
      Complex.exp (star z * z / 2 + star z * h) •
        displacement z (exponentialVector h) := by
  rw [displacement_exponential, displacedExponential, smul_smul]
  simp only [displacementMultiplier, ← Complex.exp_add]
  have he : star z * z / 2 + star z * h + (-star z * z / 2 - star z * h) = 0 := by ring
  rw [he, Complex.exp_zero, one_smul, add_comm]

/-- Strong complex differentiability at EVERY amplitude, obtained by translating
the controlled vacuum remainder through an actual continuous linear operator. -/
theorem exponential_vector_hasDerivAt (z : ℂ) :
    HasDerivAt exponentialVector (exponentialDerivative z) z := by
  have hd := ((displacement z).hasFDerivAt).comp_hasDerivAt (0 : ℂ)
    exponential_vector_hasDerivAt_zero
  have hs : HasDerivAt (fun h : ℂ => Complex.exp (star z * z / 2 + star z * h))
      (Complex.exp (star z * z / 2) * star z) 0 := by
    simpa using (((hasDerivAt_id (0 : ℂ)).const_mul (star z)).const_add
      (star z * z / 2)).cexp
  have hprod := hs.smul hd
  have hshift : HasDerivAt (fun h : ℂ => exponentialVector (z + h))
      (exponentialDerivative z) 0 := by
    convert! hprod using 1
    · funext h
      exact exponential_vector_translate z h
    · simp only [Function.comp_apply, exponential_vector_zero, mul_zero, add_zero]
      rw [displacement_vacuum, smul_smul]
      simp only [displacementMultiplier, mul_zero, sub_zero]
      have hc : (Complex.exp (star z * z / 2) * star z) *
          Complex.exp (-star z * z / 2) = star z := by
        rw [mul_comm (Complex.exp (star z * z / 2)) (star z), mul_assoc,
          ← Complex.exp_add]
        have : star z * z / 2 + -star z * z / 2 = 0 := by ring
        rw [this, Complex.exp_zero, mul_one]
      rw [hc]
      rfl
  have h := hshift.scomp_of_eq z ((hasDerivAt_id z).sub_const z) (by simp)
  simpa [Function.comp_def] using h

/-- The strong derivative has the literal differentiated Fock coefficients. -/
theorem exponential_derivative_coefficient (z : ℂ) (m : ℕ) :
    exponentialDerivative z m =
      (m : ℂ) * z ^ (m - 1) / (Real.sqrt (m.factorial : ℝ) : ℂ) := by
  have h := ((lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 m).hasFDerivAt).comp_hasDerivAt z
    (exponential_vector_hasDerivAt z)
  have hp := ((hasDerivAt_id z).pow m).div_const
    (Real.sqrt (m.factorial : ℝ) : ℂ)
  have h' : HasDerivAt (fun z : ℂ => exponentialCoefficient z m)
      (exponentialDerivative z m) z := h
  exact h'.unique (by simpa [exponentialCoefficient] using hp)

end Inflation.Bosonic

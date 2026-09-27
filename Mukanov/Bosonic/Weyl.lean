import Mukanov.Bosonic.DisplacementContinuity
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Weyl operators in the manuscript convention. The parameter norm is the
EUCLIDEAN norm, not the sup norm of an unbundled function space. The generator
identification with the unbounded quadrature graphs is a separate obligation. -/
noncomputable section
namespace Mukanov.Bosonic
open InnerProductSpace

abbrev WeylSpace := EuclideanSpace ℝ (Fin 2)

/-- alpha=(-xi_p+i xi_q)/sqrt(2), with q at index zero and p at one. -/
def weylAmplitude (ξ : WeylSpace) : ℂ :=
  ((-ξ 1 / Real.sqrt 2 : ℝ) : ℂ) + ((ξ 0 / Real.sqrt 2 : ℝ) : ℂ)*Complex.I

def weylSymplectic (ξ ζ : WeylSpace) : ℝ := ξ 0 * ζ 1 - ξ 1 * ζ 0

def weyl (ξ : WeylSpace) : FockOperator ℕ := displacement (weylAmplitude ξ)

def weylUnitary (ξ : WeylSpace) : FockSpace ℕ ≃ₗᵢ[ℂ] FockSpace ℕ :=
  displacementUnitary (weylAmplitude ξ)

lemma weyl_amplitude_add (ξ ζ : WeylSpace) :
    weylAmplitude (ξ+ζ) = weylAmplitude ξ + weylAmplitude ζ := by
  apply Complex.ext <;> simp [weylAmplitude] <;> ring

lemma weyl_amplitude_real_smul (r : ℝ) (ξ : WeylSpace) :
    weylAmplitude (r • ξ) = (r : ℂ) * weylAmplitude ξ := by
  apply Complex.ext <;> simp [weylAmplitude] <;> ring

lemma weyl_amplitude_square (ξ : WeylSpace) :
    star (weylAmplitude ξ) * weylAmplitude ξ = ((‖ξ‖^2 / 2 : ℝ) : ℂ) := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hn : ‖ξ‖^2 = (ξ 0)^2 + (ξ 1)^2 := by
    simpa [Fin.sum_univ_two] using EuclideanSpace.real_norm_sq_eq ξ
  rw [hn]
  apply Complex.ext
  · simp [weylAmplitude, pow_two, Complex.mul_re, Complex.mul_im]
    field_simp <;> ring_nf <;> simp [hsq] <;> ring
  · simp [weylAmplitude, pow_two, Complex.mul_re, Complex.mul_im] <;> ring

lemma weyl_amplitude_phase (ξ ζ : WeylSpace) :
    (weylAmplitude ξ * star (weylAmplitude ζ) - star (weylAmplitude ξ) * weylAmplitude ζ) / 2 =
      -Complex.I * (weylSymplectic ξ ζ : ℂ) / 2 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  apply Complex.ext
  · simp [weylAmplitude, weylSymplectic] <;> ring
  · simp [weylAmplitude, weylSymplectic]
    field_simp <;> ring_nf <;> simp [hsq] <;> ring

/-- Weyl multiplication with exactly the manuscript's negative phase sign. -/
theorem weyl_comp (ξ ζ : WeylSpace) :
    (weyl ξ).comp (weyl ζ) =
      Complex.exp (-Complex.I * (weylSymplectic ξ ζ : ℂ) / 2) • weyl (ξ+ζ) := by
  simp only [weyl, displacement_comp, displacementPhase, weyl_amplitude_phase,
    weyl_amplitude_add]

/-- Vacuum factor 1/4, in the same number basis and Euclidean coordinates. -/
theorem weyl_vacuum_expectation (ξ : WeylSpace) :
    inner ℂ (ket 0 : FockSpace ℕ) (weyl ξ (ket 0)) =
      Complex.exp ((-‖ξ‖^2 / 4 : ℝ) : ℂ) := by
  simp only [weyl, ← exponential_vector_zero, displacement_exponential,
    displacedExponential, inner_smul_right, exponential_vector_inner, star_zero,
    zero_mul, Complex.exp_zero, mul_one, zero_add, displacementMultiplier, mul_zero, sub_zero]
  rw [neg_mul, weyl_amplitude_square]
  congr 1
  push_cast
  ring

theorem weyl_strongly_continuous (x : FockSpace ℕ) :
    Continuous (fun ξ : WeylSpace => weyl ξ x) := by
  have h : Continuous weylAmplitude := by
    unfold weylAmplitude
    fun_prop
  exact (displacement_strongly_continuous x).comp h

@[simp] theorem weyl_unitary_apply (ξ : WeylSpace) (x : FockSpace ℕ) :
    weylUnitary ξ x = weyl ξ x := rfl

end Mukanov.Bosonic

import Inflation.Bosonic.OneModeImplementation
import Inflation.Bosonic.FockPhases

/-! Number phases implement the exact one-mode displacement law. Unit modulus
is a finite scalar condition, and the infinite Fock operator is constructed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open InnerProductSpace

def OneAmplitudeLaw (U : OneFockUnitary) (F : ℂ → ℂ) : Prop :=
  ∀ a x, displacement a (U x) = U (displacement (F a) x)

lemma one_amplitude_comp (U V : OneFockUnitary) (F G : ℂ → ℂ)
    (hU : OneAmplitudeLaw U F) (hV : OneAmplitudeLaw V G) :
    OneAmplitudeLaw (V.trans U) (fun a => G (F a)) := by
  intro a x
  change displacement a (U (V x)) = U (V (displacement (G (F a)) x))
  rw [hU, hV]

/-- The conjugate phase convention gives backward amplitude a -> z*a. -/
def onePhaseUnitary (z : ℂ) (hz : ‖z‖=1) : OneFockUnitary :=
  fockPhaseUnitary (fun n : ℕ => (star z)^n) (by intro n; simp [norm_pow,hz])

lemma one_phase_exponential (z : ℂ) (hz : ‖z‖=1) (w : ℂ) :
    onePhaseUnitary z hz (exponentialVector w) = exponentialVector (star z*w) := by
  apply lp.ext
  funext n
  simp [onePhaseUnitary, fock_phase_unitary_apply, exponential_vector_apply,
    exponentialCoefficient, mul_pow, mul_div_assoc]

lemma one_phase_multiplier (z : ℂ) (hz : ‖z‖=1) (a w : ℂ) :
    displacementMultiplier a (star z*w) = displacementMultiplier (z*a) w := by
  unfold displacementMultiplier
  congr 1
  have hn := unit_modulus_star_mul hz
  simp only [star_mul]
  linear_combination (star a*a/2)*hn

/-- Bounded-operator identity on every vector of the original Fock space. -/
theorem one_phase_amplitude (z : ℂ) (hz : ‖z‖=1) :
    OneAmplitudeLaw (onePhaseUnitary z hz) (fun a => z*a) := by
  intro a x
  let U := (onePhaseUnitary z hz : FockOperator ℕ)
  have he : (displacement a).comp U = U.comp (displacement (z*a)) := by
    apply fock_operator_ext_exponential
    intro w
    change displacement a (onePhaseUnitary z hz (exponentialVector w)) =
      onePhaseUnitary z hz (displacement (z*a) (exponentialVector w))
    rw [one_phase_exponential, displacement_exponential, displacement_exponential]
    simp only [displacedExponential, map_smul, one_phase_exponential]
    rw [one_phase_multiplier z hz a w]
    congr 1
    have hn := unit_modulus_star_mul hz
    rw [mul_add, ← mul_assoc, hn, one_mul]
  exact congrArg (fun A : FockOperator ℕ => A x) he

def onePhaseMatrix (z : ℂ) : OnePhaseMatrix := !![z.re,z.im; -z.im,z.re]

lemma one_phase_matrix_det (z : ℂ) (hz : ‖z‖=1) : Matrix.det (onePhaseMatrix z) = 1 := by
  have hn := Complex.sq_norm z
  rw [hz] at hn
  simp only [Complex.normSq_apply] at hn
  rw [Matrix.det_fin_two]
  change z.re*z.re-z.im*(-z.im)=1
  nlinarith

lemma one_phase_matrix_amplitude (z : ℂ) (xi : WeylSpace) :
    weylAmplitude (oneWeylPullback (onePhaseMatrix z) xi) = z * weylAmplitude xi := by
  apply Complex.ext <;> simp [weylAmplitude, oneWeylPullback, onePhaseMatrix,
    Fin.sum_univ_two] <;> ring

theorem one_phase_implements (z : ℂ) (hz : ‖z‖=1) :
    ImplementsOne (onePhaseUnitary z hz) (onePhaseMatrix z) := by
  intro xi x
  simpa only [weyl, one_phase_matrix_amplitude] using one_phase_amplitude z hz (weylAmplitude xi) x

end Inflation.Bosonic

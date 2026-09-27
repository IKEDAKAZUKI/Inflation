import Mukanov.Bosonic.Weyl
import Mukanov.Bosonic.PureLossExponential
import Mukanov.Bosonic.ExponentialTraceDensity

/-! Full-input characteristic action of the SAME original pure-loss channel.
No Gaussianity, positivity, normalization, centering or finite-energy condition
is imposed on the trace-class input. -/
noncomputable section
namespace Mukanov.Bosonic
open InnerProductSpace
namespace FockTraceClass

lemma bounded_pairing_rankOne {ι : Type*} (A : FockOperator ι) (u v : FockSpace ι) :
    boundedPairing A (rankOneOp u v) = inner ℂ v (A u) := by
  simp only [boundedPairing, ContinuousLinearMap.comp_apply, sandwich_rankOne,
    ContinuousLinearMap.adjoint_one, ContinuousLinearMap.one_apply, rankOneOp_trace]

def displacementKernelExponent (α w z : ℂ) : ℂ :=
  -star α*α/2 - star α*z + star w*(z+α)

lemma displacement_pairing_exponential (α w z : ℂ) :
    boundedPairing (displacement α) (rankOneOp (exponentialVector z) (exponentialVector w)) =
      Complex.exp (displacementKernelExponent α w z) := by
  rw [bounded_pairing_rankOne, displacement_exponential]
  simp only [displacedExponential, inner_smul_right, exponential_vector_inner,
    displacementMultiplier, ← Complex.exp_add, displacementKernelExponent]

lemma pure_loss_weyl_exponent (η : ℝ) (h0 : 0 ≤ η) (α w z : ℂ) :
    (1-η : ℂ)*z*star w +
      displacementKernelExponent α ((Real.sqrt η : ℂ)*w) ((Real.sqrt η : ℂ)*z) =
      -(1-η : ℂ)*star α*α/2 +
        displacementKernelExponent ((Real.sqrt η : ℂ)*α) w z := by
  have hs : (Real.sqrt η : ℂ)^2 = (η : ℂ) := by
    exact_mod_cast Real.sq_sqrt h0
  simp only [displacementKernelExponent, star_mul, Complex.star_def, Complex.conj_ofReal]
  linear_combination (z*(starRingEnd ℂ w) + (starRingEnd ℂ α)*α/2)*hs

/-- Arbitrary trace-class inputs, for the original displacement operator. -/
theorem pure_loss_displacement_characteristic
    (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) (α : ℂ) (T : FockTraceClass ℕ) :
    boundedPairing (displacement α) (pureLossLocal η h0 h1 T) =
      Complex.exp (-(1-η : ℂ)*star α*α/2) *
        boundedPairing (displacement ((Real.sqrt η : ℂ)*α)) T := by
  let F := (boundedPairing (displacement α)).comp (pureLossLocal η h0 h1)
  let G := Complex.exp (-(1-η : ℂ)*star α*α/2) •
    boundedPairing (displacement ((Real.sqrt η : ℂ)*α))
  have hFG : F = G := by
    apply trace_map_ext_exponential
    intro z w
    simp only [F, G, ContinuousLinearMap.comp_apply, smul_apply,
      pure_loss_local_exponential_dyad, map_smul, smul_eq_mul,
      displacement_pairing_exponential, ← Complex.exp_add]
    rw [pure_loss_weyl_exponent η h0]
  exact congrArg (fun L : FockTraceClass ℕ →L[ℂ] ℂ => L T) hFG

/-- The manuscript's exact 1/4 vacuum-noise factor and Euclidean argument.
The output is the old `pureLossLocal`, not a characteristic-defined replacement. -/
theorem pure_loss_weyl_characteristic
    (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) (ξ : WeylSpace) (T : FockTraceClass ℕ) :
    boundedPairing (weyl ξ) (pureLossLocal η h0 h1 T) =
      Complex.exp ((-(1-η)*‖ξ‖^2/4 : ℝ) : ℂ) *
        boundedPairing (weyl (Real.sqrt η • ξ)) T := by
  have h := pure_loss_displacement_characteristic η h0 h1 (weylAmplitude ξ) T
  have he : -(1-η : ℂ)*star (weylAmplitude ξ)*weylAmplitude ξ/2 =
      ((-(1-η)*‖ξ‖^2/4 : ℝ) : ℂ) := by
    rw [mul_assoc (-(1-η : ℂ)), weyl_amplitude_square]
    push_cast
    ring
  simpa only [he, weyl, weyl_amplitude_real_smul] using h

/-- Literal trace order used in the manuscript, obtained by proved cyclicity. -/
theorem pure_loss_weyl_trace_formula
    (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) (ξ : WeylSpace) (T : FockTraceClass ℕ) :
    fockTrace ((pureLossLocal η h0 h1 T).val * weyl ξ) =
      Complex.exp ((-(1-η)*‖ξ‖^2/4 : ℝ) : ℂ) *
        fockTrace (T.val * weyl (Real.sqrt η • ξ)) := by
  rw [← trace_cyclic, ← trace_cyclic]
  exact pure_loss_weyl_characteristic η h0 h1 ξ T

end FockTraceClass
end Mukanov.Bosonic

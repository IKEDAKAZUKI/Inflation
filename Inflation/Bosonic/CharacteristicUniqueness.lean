import Inflation.Bosonic.WeylGaussianIntegral
import Inflation.Bosonic.TraceCharacteristicContinuity
import Inflation.Bosonic.Weyl

/-! Constructive injectivity of the actual Fock characteristic transform.

The proof reconstructs all off-diagonal exponential dyads by a convergent
strong-vector Gaussian integral, transports the identity by trace-norm density,
and uses totality in the original Hilbert space. It applies to every complex
trace-class input, with NO positivity, trace-one, finite-energy or Gaussianity
assumption. This is not a moment-law uniqueness claim.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open MeasureTheory InnerProductSpace
namespace FockTraceClass

lemma trace_pairing_rank_one_image {ι : Type*} (A : FockOperator ι) (u v : FockSpace ι) :
    boundedPairing A (rankOneOp u v) = inner ℂ v (A u) := by
  simp only [boundedPairing, ContinuousLinearMap.comp_apply, sandwich_rankOne,
    ContinuousLinearMap.adjoint_one, ContinuousLinearMap.one_apply, rankOneOp_trace]

lemma rank_one_observable_pairing {ι : Type*} (u v : FockSpace ι) (T : FockTraceClass ι) :
    boundedPairing (rankOne ℂ u v) T = inner ℂ v (T.val u) := by
  rw [bounded_pairing_apply]
  change fockTrace ((rankOne ℂ u v).comp T.val) = _
  rw [rankOne_comp, fock_rank_one_trace, ContinuousLinearMap.adjoint_inner_left]

lemma weighted_characteristic_integrable (z w : ℂ) (T : FockTraceClass ℕ) :
    Integrable (fun p : ℝ × ℝ => displacementDyadWeight z w p *
      displacementCharacteristic T (planeAmplitude p)) := by
  have hc := (plane_gaussian_continuous (1/2) (-star w) z (star w*z)).mul
    ((displacement_characteristic_continuous T).comp plane_amplitude_continuous)
  apply ((displacement_dyad_weight_integrable z w).norm.mul_const ‖T‖).mono' hc.aestronglyMeasurable
  filter_upwards [] with p
  change ‖displacementDyadWeight z w p * displacementCharacteristic T (planeAmplitude p)‖ ≤
    ‖displacementDyadWeight z w p‖ * ‖T‖
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (displacement_characteristic_bound T _) (norm_nonneg _)

/-- A continuous functional on the complete trace class, built from actual
characteristic values and an absolutely integrable weight. -/
def integratedCharacteristicDyad (z w : ℂ) : FockTraceClass ℕ →L[ℂ] ℂ :=
  ({toFun := fun T => ∫ p : ℝ × ℝ, displacementDyadWeight z w p *
        displacementCharacteristic T (planeAmplitude p)
    map_add' := by
      intro T S
      simp only [displacementCharacteristic, map_add, mul_add]
      exact integral_add (weighted_characteristic_integrable z w T)
        (weighted_characteristic_integrable z w S)
    map_smul' := by
      intro c T
      simp only [displacementCharacteristic, map_smul, smul_eq_mul]
      simp_rw [mul_left_comm (displacementDyadWeight z w _) c]
      rw [integral_const_mul]
      rfl} : FockTraceClass ℕ →ₗ[ℂ] ℂ).mkContinuous (displacementDyadBound z w) (by
        intro T
        change ‖∫ p : ℝ × ℝ, displacementDyadWeight z w p *
          displacementCharacteristic T (planeAmplitude p)‖ ≤ displacementDyadBound z w * ‖T‖
        calc
          _ ≤ ∫ p : ℝ × ℝ, ‖displacementDyadWeight z w p *
              displacementCharacteristic T (planeAmplitude p)‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ p : ℝ × ℝ, ‖displacementDyadWeight z w p‖ * ‖T‖ := by
            apply integral_mono (weighted_characteristic_integrable z w T).norm
              ((displacement_dyad_weight_integrable z w).norm.mul_const ‖T‖)
            intro p
            change ‖displacementDyadWeight z w p * displacementCharacteristic T (planeAmplitude p)‖ ≤
              ‖displacementDyadWeight z w p‖ * ‖T‖
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (displacement_characteristic_bound T _) (norm_nonneg _)
          _ = _ := by rw [integral_mul_const]; rfl)

@[simp] lemma integrated_characteristic_dyad_apply (z w : ℂ) (T : FockTraceClass ℕ) :
    integratedCharacteristicDyad z w T =
      ∫ p : ℝ × ℝ, displacementDyadWeight z w p * displacementCharacteristic T (planeAmplitude p) := rfl

/-- The strong-vector reconstruction and the trace-class functional are connected
on the ENTIRE trace class, rather than just on coherent density inputs. -/
theorem integrated_characteristic_pairing (z w : ℂ) :
    integratedCharacteristicDyad z w = boundedPairing (integratedDisplacementDyad z w) := by
  apply trace_map_ext_exponential
  intro a b
  rw [integrated_characteristic_dyad_apply, trace_pairing_rank_one_image,
    integrated_displacement_dyad_apply]
  change (∫ p : ℝ × ℝ, displacementDyadWeight z w p *
    displacementCharacteristic (rankOneOp (exponentialVector a) (exponentialVector b))
      (planeAmplitude p)) =
    (innerSL ℂ (exponentialVector b))
      (∫ p : ℝ × ℝ, displacementDyadIntegrand z w (exponentialVector a) p)
  rw [← (innerSL ℂ (exponentialVector b)).integral_comp_comm
    (displacement_dyad_integrand_integrable z w (exponentialVector a))]
  simp only [displacement_characteristic_rankOne, innerSL_apply_apply,
    displacementDyadIntegrand, inner_smul_right]

/-- Explicit inversion at every exponential matrix element, on the actual S1. -/
theorem characteristic_reconstructs_exponential_matrix (T : FockTraceClass ℕ) (z w : ℂ) :
    (∫ p : ℝ × ℝ, displacementDyadWeight z w p * displacementCharacteristic T (planeAmplitude p)) =
      (Real.pi : ℂ) * inner ℂ (exponentialVector w) (T.val (exponentialVector z)) := by
  rw [← integrated_characteristic_dyad_apply, integrated_characteristic_pairing,
    integrated_displacement_dyad_eq_rankOne, bounded_pairing_smul_left,
    rank_one_observable_pairing]

/-- No nonzero trace-class operator has identically zero characteristic function. -/
theorem eq_zero_of_displacement_characteristic (T : FockTraceClass ℕ)
    (h : ∀ α : ℂ, displacementCharacteristic T α = 0) : T = 0 := by
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hm (z w : ℂ) : inner ℂ (exponentialVector w) (T.val (exponentialVector z)) = 0 := by
    have hi := characteristic_reconstructs_exponential_matrix T z w
    simp only [h, mul_zero, integral_zero] at hi
    exact (mul_eq_zero.mp hi.symm).resolve_left hp
  apply Subtype.ext
  change T.val = (0 : FockOperator ℕ)
  apply fock_operator_ext_exponential
  intro z
  change T.val (exponentialVector z) = 0
  apply eq_zero_of_inner_exponential_vector
  intro w
  rw [← inner_conj_symm, hm z w]
  simp

/-- All-input characteristic injectivity. There is no restriction to states,
finite energy, finite rank, Gaussian inputs or centered inputs. -/
theorem displacement_characteristic_injective :
    Function.Injective displacementCharacteristic := by
  intro T S h
  apply sub_eq_zero.mp
  apply eq_zero_of_displacement_characteristic
  intro α
  change boundedPairing (displacement α) (T-S) = 0
  rw [map_sub]
  exact sub_eq_zero.mpr (congrFun h α)

/-- The manuscript's literal trace order, not a separately assigned formula. -/
def actualWeylCharacteristic (T : FockTraceClass ℕ) (ξ : WeylSpace) : ℂ :=
  fockTrace (T.val * weyl ξ)

lemma actual_weyl_characteristic_eq (T : FockTraceClass ℕ) (ξ : WeylSpace) :
    actualWeylCharacteristic T ξ = displacementCharacteristic T (weylAmplitude ξ) := by
  unfold actualWeylCharacteristic displacementCharacteristic weyl
  rw [bounded_pairing_apply, trace_cyclic]

/-- Every complex displacement is one of the original real Weyl coordinates. -/
theorem weyl_amplitude_surjective : Function.Surjective weylAmplitude := by
  intro α
  let ξ : WeylSpace := WithLp.toLp 2 ![Real.sqrt 2 * α.im, -Real.sqrt 2 * α.re]
  refine ⟨ξ, ?_⟩
  have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  apply Complex.ext <;> simp [weylAmplitude, ξ, hs]

/-- Constructive injectivity in EXACTLY the original Weyl convention. -/
theorem actual_weyl_characteristic_injective :
    Function.Injective actualWeylCharacteristic := by
  intro T S h
  apply displacement_characteristic_injective
  funext α
  obtain ⟨ξ, rfl⟩ := weyl_amplitude_surjective α
  simpa only [actual_weyl_characteristic_eq] using congrFun h ξ

/-- Equality of actual trace-class maps from their full-input Weyl action.
This does not assert existence of a general Gaussian map from a matrix pair. -/
theorem actual_map_eq_of_weyl_action {E : Type*} (C D : E → FockTraceClass ℕ)
    (h : ∀ T ξ, actualWeylCharacteristic (C T) ξ = actualWeylCharacteristic (D T) ξ) : C = D := by
  funext T
  apply actual_weyl_characteristic_injective
  funext ξ
  exact h T ξ

end FockTraceClass
end Inflation.Bosonic

import Inflation.Bosonic.TensorObservables
import Inflation.Bosonic.CharacteristicUniqueness
import Inflation.Bosonic.LocalChannelTMSV

/-! Joint characteristic functions on the SAME two-mode trace class.
A bounded weighted partial trace reduces uniqueness to the proved one-mode
strong-integral reconstruction. No operator-norm Bochner integral is used. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace MeasureTheory
open FockTraceClass

lemma actual_weyl_characteristic_pairing (T : FockTraceClass ℕ) (ξ : WeylSpace) :
    actualWeylCharacteristic T ξ = boundedPairing (weyl ξ) T :=
  (trace_cyclic (weyl ξ) T).symm

/-- Literal bounded Weyl operators on both original Fock factors. -/
def jointWeylCharacteristic (T : FockTraceClass (ℕ × ℕ)) (ξ ζ : WeylSpace) : ℂ :=
  boundedPairing (fockTensorOperator (weyl ξ) (weyl ζ)) T

lemma joint_weyl_characteristic_trace (T : FockTraceClass (ℕ × ℕ)) (ξ ζ : WeylSpace) :
    jointWeylCharacteristic T ξ ζ =
      fockTrace (T.val * fockTensorOperator (weyl ξ) (weyl ζ)) := by
  rw [jointWeylCharacteristic, bounded_pairing_apply, trace_cyclic]

lemma joint_weyl_weighted_reference (T : FockTraceClass (ℕ × ℕ)) (ξ ζ : WeylSpace) :
    jointWeylCharacteristic T ξ ζ =
      actualWeylCharacteristic (weightedReference (weyl ξ) T) ζ := by
  rw [actual_weyl_characteristic_pairing]
  exact (congrArg (fun F : FockTraceClass (ℕ × ℕ) →L[ℂ] ℂ => F T)
    (weighted_reference_pairing (weyl ξ) (weyl ζ))).symm

lemma reference_block_pairing {ι κ : Type*} (A : FockOperator ι) (r s : κ)
    (T : FockTraceClass (ι × κ)) :
    boundedPairing A (referenceBlock r s T) =
      boundedPairing (fockTensorOperator A (rankOne ℂ (ket s) (ket r))) T := by
  classical
  have he : (boundedPairing A).comp (referenceBlock r s) =
      boundedPairing (fockTensorOperator A (rankOne ℂ (ket s) (ket r))) := by
    apply trace_map_ext_matrix_units
    rintro ⟨i,e⟩ ⟨j,f⟩
    have hx : rankOneOp (ket (i,e)) (ket (j,f)) =
        rightCrossProduct (ket e) (ket f) (rankOneOp (ket i) (ket j)) := by
      simp only [right_cross_product_rankOne, fock_product_kets]
    simp only [ContinuousLinearMap.comp_apply]
    rw [hx, reference_block_cross_product, map_smul, tensor_pairing_cross_product]
    by_cases hre : r = e <;> by_cases hsf : s = f <;>
      simp [rankOne_apply, ket_inner, inner_smul_right, inner_ket, smul_eq_mul,
        ket_apply, eq_comm, hre, hsf]
  exact congrArg (fun F : FockTraceClass (ι × κ) →L[ℂ] ℂ => F T) he

/-- Joint Weyl separation for arbitrary complex trace-class operators.
Positivity, normalization, Gaussianity and finite energy are unnecessary. -/
theorem eq_zero_of_joint_weyl_characteristic (T : FockTraceClass (ℕ × ℕ))
    (h : ∀ ξ ζ, jointWeylCharacteristic T ξ ζ = 0) : T = 0 := by
  have hw : ∀ ξ, weightedReference (weyl ξ) T = 0 := by
    intro ξ
    apply actual_weyl_characteristic_injective
    funext ζ
    rw [← joint_weyl_weighted_reference]
    rw [h, actual_weyl_characteristic_pairing, map_zero]
  have hb : ∀ r s, referenceBlock r s T = 0 := by
    intro r s
    apply actual_weyl_characteristic_injective
    funext ξ
    rw [actual_weyl_characteristic_pairing, actual_weyl_characteristic_pairing,
      reference_block_pairing, map_zero]
    have he := congrArg (fun F : FockTraceClass (ℕ × ℕ) →L[ℂ] ℂ => F T)
      (weighted_reference_pairing (weyl ξ) (rankOne ℂ (ket s) (ket r)))
    change boundedPairing (rankOne ℂ (ket s) (ket r)) (weightedReference (weyl ξ) T) = _ at he
    rw [hw, map_zero] at he
    exact he.symm
  apply Subtype.ext
  apply operator_ext_ket
  rintro ⟨b,s⟩
  apply lp.ext
  funext p
  rcases p with ⟨a,r⟩
  have he := reference_block_coefficient r s T a b
  rw [hb] at he
  simpa only [val_zero, ContinuousLinearMap.zero_apply, inner_zero_right,
    ket_inner, lp.coeFn_zero, Pi.zero_apply] using he.symm

/-- The full two-mode characteristic function is injective on the original
trace-class Banach space, including non-Gaussian off-diagonal operators. -/
theorem joint_weyl_characteristic_injective : Function.Injective jointWeylCharacteristic := by
  intro T S h
  apply sub_eq_zero.mp
  apply eq_zero_of_joint_weyl_characteristic
  intro ξ ζ
  change boundedPairing _ (T-S) = 0
  rw [map_sub]
  exact sub_eq_zero.mpr (congrFun (congrFun h ξ) ζ)

/-- The actual joint pairing reduces to a characteristic function of a
bounded weighted partial trace, rather than an operator-norm integral. -/
lemma tensor_displacement_pairing (T : FockTraceClass (ℕ × ℕ))
    (A : FockOperator ℕ) (β : ℂ) :
    boundedPairing (fockTensorOperator A (displacement β)) T =
      displacementCharacteristic (weightedReference A T) β := by
  exact (congrArg (fun L : FockTraceClass (ℕ × ℕ) →L[ℂ] ℂ => L T)
    (weighted_reference_pairing A (displacement β))).symm

/-- A real integrable majorant for the joint trace pairing. -/
lemma joint_weighted_displacement_bound (T : FockTraceClass (ℕ × ℕ))
    (A : FockOperator ℕ) (z w : ℂ) (p : ℝ × ℝ) :
    ‖displacementDyadWeight z w p *
      boundedPairing (fockTensorOperator A (displacement (planeAmplitude p))) T‖ ≤
      ‖displacementDyadWeight z w p‖ * ‖weightedReference A T‖ := by
  rw [tensor_displacement_pairing, norm_mul]
  exact mul_le_mul_of_nonneg_left (displacement_characteristic_bound _ _)
    (norm_nonneg _)

/-- Absolute integrability is derived from the proved one-mode reconstruction. -/
theorem joint_weighted_displacement_integrable (T : FockTraceClass (ℕ × ℕ))
    (A : FockOperator ℕ) (z w : ℂ) :
    Integrable (fun p : ℝ × ℝ => displacementDyadWeight z w p *
      boundedPairing (fockTensorOperator A (displacement (planeAmplitude p))) T) := by
  simp_rw [tensor_displacement_pairing]
  exact weighted_characteristic_integrable z w (weightedReference A T)

/-- The trace/integral interchange is an actual off-diagonal dyad identity
on the same two-mode trace class, with the preceding real integrable bound. -/
theorem joint_displacement_dyad_reconstruction (T : FockTraceClass (ℕ × ℕ))
    (A : FockOperator ℕ) (z w : ℂ) :
    (∫ p : ℝ × ℝ, displacementDyadWeight z w p *
      boundedPairing (fockTensorOperator A (displacement (planeAmplitude p))) T) =
      (Real.pi : ℂ) * boundedPairing
        (fockTensorOperator A (rankOne ℂ (exponentialVector z) (exponentialVector w))) T := by
  simp_rw [tensor_displacement_pairing]
  rw [characteristic_reconstructs_exponential_matrix]
  have he := congrArg (fun L : FockTraceClass (ℕ × ℕ) →L[ℂ] ℂ => L T)
    (weighted_reference_pairing A (rankOne ℂ (exponentialVector z) (exponentialVector w)))
  change boundedPairing (rankOne ℂ (exponentialVector z) (exponentialVector w))
    (weightedReference A T) = _ at he
  rw [rank_one_observable_pairing] at he
  rw [he]

namespace FockChannel

/-- An actual all-input local Weyl law extends to the same channel on arbitrary
joint inputs. Product compatibility, complex polarization and trace-norm
matrix-unit density supply the extension, rather than a Gaussian-state premise. -/
theorem tensor_weyl_action (C : FockChannel ℕ ℕ)
    (F : WeylSpace → WeylSpace) (g : WeylSpace → ℂ)
    (hC : ∀ T ξ, actualWeylCharacteristic (C.map T) ξ =
      g ξ * actualWeylCharacteristic T (F ξ))
    (T : FockTraceClass (ℕ × ℕ)) (ξ ζ : WeylSpace) :
    jointWeylCharacteristic (C.tensor ℕ T) ξ ζ =
      g ξ * jointWeylCharacteristic T (F ξ) ζ := by
  have he : (boundedPairing (fockTensorOperator (weyl ξ) (weyl ζ))).comp (C.tensor ℕ) =
      g ξ • boundedPairing (fockTensorOperator (weyl (F ξ)) (weyl ζ)) := by
    apply trace_map_ext_matrix_units
    rintro ⟨i,e⟩ ⟨j,f⟩
    have hx : rankOneOp (ket (i,e)) (ket (j,f)) =
        rightCrossProduct (ket e) (ket f) (rankOneOp (ket i) (ket j)) := by
      simp only [right_cross_product_rankOne, fock_product_kets]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply]
    rw [hx, tensor_cross_product, tensor_pairing_cross_product, tensor_pairing_cross_product]
    simp_rw [← actual_weyl_characteristic_pairing]
    rw [hC]
    simp only [smul_eq_mul]
    ring
  exact congrArg (fun L : FockTraceClass (ℕ × ℕ) →L[ℂ] ℂ => L T) he

/-- The joint law is connected to the original source TMSV and its actual
output. This theorem does not assert existence of a general Gaussian channel. -/
theorem source_tmsv_joint_weyl_action (C : FockChannel ℕ ℕ)
    (F : WeylSpace → WeylSpace) (g : WeylSpace → ℂ)
    (hC : ∀ T ξ, actualWeylCharacteristic (C.map T) ξ =
      g ξ * actualWeylCharacteristic T (F ξ))
    (n : ℝ) (hn : 0 < n) (ξ ζ : WeylSpace) :
    jointWeylCharacteristic (C.sourceTMSVOutput n hn) ξ ζ =
      g ξ * jointWeylCharacteristic (ofDensity (sourceTMSV n hn)) (F ξ) ζ :=
  tensor_weyl_action C F g hC _ ξ ζ

/-- A separately constructed joint candidate is the SAME source output once
its full characteristic law is established, without a covariance shortcut. -/
theorem source_tmsv_output_eq_of_joint_weyl (C : FockChannel ℕ ℕ)
    (F : WeylSpace → WeylSpace) (g : WeylSpace → ℂ)
    (hC : ∀ T ξ, actualWeylCharacteristic (C.map T) ξ =
      g ξ * actualWeylCharacteristic T (F ξ))
    (n : ℝ) (hn : 0 < n) (S : FockTraceClass (ℕ × ℕ))
    (hS : ∀ ξ ζ, jointWeylCharacteristic S ξ ζ =
      g ξ * jointWeylCharacteristic (ofDensity (sourceTMSV n hn)) (F ξ) ζ) :
    C.sourceTMSVOutput n hn = S := by
  apply joint_weyl_characteristic_injective
  funext ξ ζ
  exact (source_tmsv_joint_weyl_action C F g hC n hn ξ ζ).trans (hS ξ ζ).symm

end FockChannel
end Inflation.Bosonic

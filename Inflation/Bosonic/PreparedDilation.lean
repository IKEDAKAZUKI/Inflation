import Inflation.Bosonic.DensityPreparation
import Inflation.Bosonic.JointCharacteristic

/-! The original retained-environment preparation as an actual all-reference
trace-class channel, given an actual implementing unitary. Its all-input law
is derived from the unitary's observable intertwining and the actual retained
marginal, not assigned to a map by definition. General Gaussian unitary/state
existence and output energy/covariance construction remain separate obligations. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace
open scoped ComplexOrder ENNReal
open FockTraceClass

namespace FockTraceClass

lemma isometry_push_pairing {ι μ : Type*} (V : FockSpace ι →ₗᵢ[ℂ] FockSpace μ)
    (A : FockOperator μ) (T : FockTraceClass ι) :
    boundedPairing A (isometryPush V T) =
      boundedPairing (V.toContinuousLinearMap.adjoint.comp (A.comp V.toContinuousLinearMap)) T := by
  have he : (boundedPairing A).comp (isometryPush V) =
      boundedPairing (V.toContinuousLinearMap.adjoint.comp (A.comp V.toContinuousLinearMap)) := by
    apply trace_map_ext_matrix_units
    intro i j
    simp only [ContinuousLinearMap.comp_apply, isometryPush_rankOne,
      trace_pairing_rank_one_image, ContinuousLinearMap.adjoint_inner_right]
    rfl
  exact congrArg (fun L : FockTraceClass ι →L[ℂ] ℂ => L T) he

/-- The environment actually retained from the specified reference state. -/
def retainedEnvironment {ι ε : Type*} (reference : FockTraceClass (ι × ε)) : FockTraceClass ε :=
  partialTrace (swapFactors reference)

theorem retained_environment_density {ι ε : Type*}
    (reference : FockTraceClass (ι × ε)) (h : IsDensity reference) :
    IsDensity (retainedEnvironment reference) := by
  constructor
  · exact partial_trace_nonneg _ (sandwich_nonneg _ reference h.1)
  · change trace (partialTrace (isometryPush fockSwap.toLinearIsometry reference)) = 1
    rw [partial_trace_trace, isometryPush_trace, h.2]

end FockTraceClass

/-- Genuine U (T tensor sigma) U* followed by the genuine partial trace. -/
def preparedDilation {ι ε : Type}
    (U : FockSpace (ι × ε) ≃ₗᵢ[ℂ] FockSpace (ι × ε))
    (σ : FockTraceClass ε) (hσ : IsDensity σ) : FockChannel ι ι :=
  (partialTraceFockChannel ι ε).comp
    ((isometryFockChannel U.toLinearIsometry).comp (prepareEnvironmentFockChannel ι ε σ hσ))

@[simp] theorem prepared_dilation_map {ι ε : Type}
    (U : FockSpace (ι × ε) ≃ₗᵢ[ℂ] FockSpace (ι × ε))
    (σ : FockTraceClass ε) (hσ : IsDensity σ) (T : FockTraceClass ι) :
    (preparedDilation U σ hσ).map T =
      partialTrace (isometryPush U.toLinearIsometry (densityInsertion σ T)) := rfl

/-- Exactly the replacement preparation, with the same reference marginal. -/
def retainedDilation {ι ε : Type}
    (U : FockSpace (ι × ε) ≃ₗᵢ[ℂ] FockSpace (ι × ε))
    (reference : FockTraceClass (ι × ε)) (h : IsDensity reference) : FockChannel ι ι :=
  preparedDilation U (retainedEnvironment reference) (retained_environment_density reference h)

/-- The source X-transpose argument in the original Euclidean Weyl coordinates. -/
def weylPullback (X : Matrix (Fin 2) (Fin 2) ℝ) (ξ : WeylSpace) : WeylSpace :=
  WithLp.toLp 2 (X.transpose.mulVec ξ)

/-- Full trace-class characteristic law from a constructed dilation.
The hypothesis is the implementing unitary's observable identity. It is not
an assumption about Gaussian output covariance, energy, or EB. -/
theorem prepared_dilation_weyl_law
    (U : FockSpace (ℕ × ℕ) ≃ₗᵢ[ℂ] FockSpace (ℕ × ℕ))
    (σ : FockTraceClass ℕ) (hσ : IsDensity σ)
    (A B : Matrix (Fin 2) (Fin 2) ℝ)
    (hU : ∀ ξ, U.toLinearIsometry.toContinuousLinearMap.adjoint.comp
      ((fockTensorOperator (weyl ξ) 1).comp U.toLinearIsometry.toContinuousLinearMap) =
        fockTensorOperator (weyl (weylPullback A ξ)) (weyl (weylPullback B ξ)))
    (T : FockTraceClass ℕ) (ξ : WeylSpace) :
    actualWeylCharacteristic ((preparedDilation U σ hσ).map T) ξ =
      actualWeylCharacteristic T (weylPullback A ξ) *
        actualWeylCharacteristic σ (weylPullback B ξ) := by
  rw [actual_weyl_characteristic_pairing, prepared_dilation_map]
  have hd (S : FockTraceClass (ℕ × ℕ)) :
      boundedPairing (weyl ξ) (partialTrace S) =
        boundedPairing (fockTensorOperator (weyl ξ) (1 : FockOperator ℕ)) S := by
    rw [fock_tensor_one, bounded_pairing_apply, bounded_pairing_apply]
    exact partial_trace_duality (weyl ξ) S
  rw [hd, isometry_push_pairing, hU, density_insertion_tensor_pairing σ hσ]
  rw [actual_weyl_characteristic_pairing, actual_weyl_characteristic_pairing]

/-- The original reference state supplies the actual marginal in the all-input law. -/
theorem retained_dilation_weyl_law
    (U : FockSpace (ℕ × ℕ) ≃ₗᵢ[ℂ] FockSpace (ℕ × ℕ))
    (reference : FockTraceClass (ℕ × ℕ)) (h : IsDensity reference)
    (A B : Matrix (Fin 2) (Fin 2) ℝ)
    (hU : ∀ ξ, U.toLinearIsometry.toContinuousLinearMap.adjoint.comp
      ((fockTensorOperator (weyl ξ) 1).comp U.toLinearIsometry.toContinuousLinearMap) =
        fockTensorOperator (weyl (weylPullback A ξ)) (weyl (weylPullback B ξ)))
    (T : FockTraceClass ℕ) (ξ : WeylSpace) :
    actualWeylCharacteristic ((retainedDilation U reference h).map T) ξ =
      actualWeylCharacteristic T (weylPullback A ξ) *
        actualWeylCharacteristic (retainedEnvironment reference) (weylPullback B ξ) :=
  prepared_dilation_weyl_law U _ (retained_environment_density reference h) A B hU T ξ

/-- The SAME constructed replacement map acting on the SAME source TMSV. -/
theorem retained_dilation_source_tmsv_joint_law
    (U : FockSpace (ℕ × ℕ) ≃ₗᵢ[ℂ] FockSpace (ℕ × ℕ))
    (reference : FockTraceClass (ℕ × ℕ)) (h : IsDensity reference)
    (A B : Matrix (Fin 2) (Fin 2) ℝ)
    (hU : ∀ ξ, U.toLinearIsometry.toContinuousLinearMap.adjoint.comp
      ((fockTensorOperator (weyl ξ) 1).comp U.toLinearIsometry.toContinuousLinearMap) =
        fockTensorOperator (weyl (weylPullback A ξ)) (weyl (weylPullback B ξ)))
    (n : ℝ) (hn : 0 < n) (ξ ζ : WeylSpace) :
    jointWeylCharacteristic ((retainedDilation U reference h).sourceTMSVOutput n hn) ξ ζ =
      actualWeylCharacteristic (retainedEnvironment reference) (weylPullback B ξ) *
        jointWeylCharacteristic (ofDensity (sourceTMSV n hn)) (weylPullback A ξ) ζ := by
  apply FockChannel.source_tmsv_joint_weyl_action
  intro T ξ
  rw [retained_dilation_weyl_law U reference h A B hU, mul_comm]

end Inflation.Bosonic

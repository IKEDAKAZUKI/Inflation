import Mukanov.Bosonic.PreparedDilation

/-! Independent source-facing specifications for review v32 / external v22.
The dilation specifications start with an ACTUAL Hilbert unitary and ACTUAL
reference density. They do not certify construction of Gaussian implementers,
finite output energy, covariance transport, or the manuscript's EB sufficiency. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Mukanov.PaperSpecV32
open Mukanov.Bosonic InnerProductSpace MeasureTheory
open Mukanov.Bosonic.FockTraceClass

/-- Arbitrary complex trace-class inputs, with the manuscript's trace order. -/
def OriginalJointWeylInjectivity : Prop :=
  ∀ T S : FockTraceClass (ℕ × ℕ),
    (∀ ξ ζ : WeylSpace,
      fockTrace (T.val * fockTensorOperator (weyl ξ) (weyl ζ)) =
      fockTrace (S.val * fockTensorOperator (weyl ξ) (weyl ζ))) → T = S

theorem originalJointWeylInjectivity_checked : OriginalJointWeylInjectivity := by
  intro T S h
  apply joint_weyl_characteristic_injective
  funext ξ ζ
  simpa only [joint_weyl_characteristic_trace] using h ξ ζ

/-- Integrability AND the actual trace-pairing identity are conclusions. -/
def OriginalJointStrongIntegralPairing : Prop :=
  ∀ (T : FockTraceClass (ℕ × ℕ)) (A : FockOperator ℕ) (z w : ℂ),
    Integrable (fun p : ℝ × ℝ => displacementDyadWeight z w p *
      boundedPairing (fockTensorOperator A (displacement (planeAmplitude p))) T) ∧
    (∀ p : ℝ × ℝ,
      ‖displacementDyadWeight z w p *
        boundedPairing (fockTensorOperator A (displacement (planeAmplitude p))) T‖ ≤
        ‖displacementDyadWeight z w p‖ * ‖weightedReference A T‖) ∧
    (∫ p : ℝ × ℝ, displacementDyadWeight z w p *
      boundedPairing (fockTensorOperator A (displacement (planeAmplitude p))) T) =
      (Real.pi : ℂ) * boundedPairing
        (fockTensorOperator A (rankOne ℂ (exponentialVector z) (exponentialVector w))) T

theorem originalJointStrongIntegralPairing_checked : OriginalJointStrongIntegralPairing := by
  intro T A z w
  exact ⟨joint_weighted_displacement_integrable T A z w,
    joint_weighted_displacement_bound T A z w,
    joint_displacement_dyad_reconstruction T A z w⟩

/-- A legitimate local law about an existing channel, extended to arbitrary
joint inputs of that SAME channel. No output Gaussianity/covariance is assumed. -/
def OriginalJointChannelLaw : Prop :=
  ∀ (C : FockChannel ℕ ℕ) (F : WeylSpace → WeylSpace) (g : WeylSpace → ℂ),
    (∀ T ξ, fockTrace ((C.map T).val * weyl ξ) = g ξ * fockTrace (T.val * weyl (F ξ))) →
    ∀ (T : FockTraceClass (ℕ × ℕ)) (ξ ζ : WeylSpace),
      fockTrace ((C.tensor ℕ T).val * fockTensorOperator (weyl ξ) (weyl ζ)) =
        g ξ * fockTrace (T.val * fockTensorOperator (weyl (F ξ)) (weyl ζ))

theorem originalJointChannelLaw_checked : OriginalJointChannelLaw := by
  intro C F g h T ξ ζ
  simpa only [joint_weyl_characteristic_trace] using FockChannel.tensor_weyl_action C F g h T ξ ζ

/-- Actual isometry implementation on every reference type is constructed. -/
def OriginalIsometryAllReferenceChannel : Prop :=
  ∀ (ι μ : Type) (V : FockSpace ι →ₗᵢ[ℂ] FockSpace μ), ∃ C : FockChannel ι μ,
    (∀ T, C.map T = sandwich V.toContinuousLinearMap V.toContinuousLinearMap.adjoint T) ∧
    ∀ (κ : Type) (T : FockTraceClass (ι × κ)),
      C.tensor κ T = isometryPush (fockAmplifyIsometry V) T

theorem originalIsometryAllReferenceChannel_checked : OriginalIsometryAllReferenceChannel := by
  intro ι μ V
  exact ⟨isometryFockChannel V, fun _ => rfl, fun _ _ => rfl⟩

/-- The mixed environment is the input density itself, via its proved CFC
column expansion. Positivity and trace preservation are supplied by C's construction. -/
def OriginalMixedEnvironmentPreparation : Prop :=
  ∀ (ι ε : Type) (σ : FockTraceClass ε), IsDensity σ →
    ∃ C : FockChannel ι (ι × ε),
      (∀ T, C.map T = densityInsertion σ T) ∧
      (∀ (κ : Type) (T : FockTraceClass (ι × κ)),
        C.tensor κ T = densityReferenceInsertion σ T) ∧
      ∀ (T : FockTraceClass ι) (A : FockOperator ι) (B : FockOperator ε),
        boundedPairing (fockTensorOperator A B) (C.map T) =
          boundedPairing A T * boundedPairing B σ

theorem originalMixedEnvironmentPreparation_checked : OriginalMixedEnvironmentPreparation := by
  intro ι ε σ hσ
  refine ⟨prepareEnvironmentFockChannel ι ε σ hσ, fun _ => rfl, fun _ _ => rfl, ?_⟩
  intro T A B
  exact density_insertion_tensor_pairing σ hσ A B T

/-- SAME reference state and SAME retained marginal, given an ACTUAL U.
General Gaussian existence and finite-energy conclusions are deliberately absent. -/
def OriginalRetainedEnvironmentDilation : Prop :=
  ∀ (ι ε : Type) (U : FockSpace (ι × ε) ≃ₗᵢ[ℂ] FockSpace (ι × ε))
    (reference : FockTraceClass (ι × ε)), IsDensity reference →
      IsDensity (partialTrace (swapFactors reference)) ∧
      ∃ C : FockChannel ι ι, ∀ T : FockTraceClass ι,
        C.map T = partialTrace (isometryPush U.toLinearIsometry
          (densityInsertion (partialTrace (swapFactors reference)) T))

theorem originalRetainedEnvironmentDilation_checked : OriginalRetainedEnvironmentDilation := by
  intro ι ε U reference h
  exact ⟨retained_environment_density reference h, retainedDilation U reference h, fun _ => rfl⟩

/-- Literal source TMSV output of the constructed retained-environment map.
The only dynamical premise is the ACTUAL U's observable intertwining. -/
def OriginalRetainedSourceTMSVJointLaw : Prop :=
  ∀ (U : FockSpace (ℕ × ℕ) ≃ₗᵢ[ℂ] FockSpace (ℕ × ℕ))
    (reference : FockTraceClass (ℕ × ℕ)) (h : IsDensity reference)
    (A B : Matrix (Fin 2) (Fin 2) ℝ),
    (∀ ξ, U.toLinearIsometry.toContinuousLinearMap.adjoint.comp
      ((fockTensorOperator (weyl ξ) 1).comp U.toLinearIsometry.toContinuousLinearMap) =
        fockTensorOperator (weyl (weylPullback A ξ)) (weyl (weylPullback B ξ))) →
    ∀ (n : ℝ) (hn : 0 < n) (ξ ζ : WeylSpace),
      fockTrace (((retainedDilation U reference h).sourceTMSVOutput n hn).val *
        fockTensorOperator (weyl ξ) (weyl ζ)) =
        fockTrace ((partialTrace (swapFactors reference)).val * weyl (weylPullback B ξ)) *
        fockTrace ((sourceTMSV n hn).operator *
          fockTensorOperator (weyl (weylPullback A ξ)) (weyl ζ))

theorem originalRetainedSourceTMSVJointLaw_checked : OriginalRetainedSourceTMSVJointLaw := by
  intro U reference h A B hU n hn ξ ζ
  simpa only [joint_weyl_characteristic_trace, actualWeylCharacteristic, retainedEnvironment, ofDensity]
    using retained_dilation_source_tmsv_joint_law U reference h A B hU n hn ξ ζ

end Mukanov.PaperSpecV32

import Mukanov.Bosonic.PureLossComposition
import Mukanov.Bosonic.WeylQuadratureCore

/-! Independent source-facing contracts for review v31.
The original full trace class and Weyl convention are retained. The quadrature
connection is stated on a Hilbert-dense test family, not asserted to identify
maximal/self-adjoint domains. General Gaussian MS/QSI existence, its output
moments and EB realization are NOT premises disguised as completed theorems.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Mukanov.PaperSpecV31
open Mukanov.Bosonic InnerProductSpace MeasureTheory
open Mukanov.Bosonic.FockTraceClass

/-- Hilbert-norm differentiability, not merely differentiation of coefficients. -/
def OriginalStrongFockDerivative : Prop :=
  ∀ z : ℂ, ∃ v : FockSpace ℕ,
    HasDerivAt exponentialVector v z ∧
    ∀ m : ℕ, v m = (m : ℂ)*z^(m-1)/(Real.sqrt (m.factorial : ℝ) : ℂ)

theorem originalStrongFockDerivative_checked : OriginalStrongFockDerivative := by
  intro z
  exact ⟨exponentialDerivative z, exponential_vector_hasDerivAt z,
    exponential_derivative_coefficient z⟩

/-- Old quadrature images are outputs. Totality is Hilbert-space density only;
no graph-norm core or maximal-domain equality is claimed here. -/
def OriginalQuadratureWeylTestFamily : Prop :=
  (Submodule.span ℂ (Set.range (fun p : ℂ × ℂ =>
    fockProduct (exponentialVector p.1) (exponentialVector p.2)))).topologicalClosure = ⊤ ∧
  ∀ (ξ : WeylSpace) (z w : ℂ), ∃ R : Fin 2 × Fin 2 → FockSpace (ℕ × ℕ),
    (∀ i, HasQuadratureImage i (fockProduct (exponentialVector z) (exponentialVector w)) (R i)) ∧
    HasDerivAt (fun t : ℝ => fockAmplifyOperator (weyl (t • ξ))
      (fockProduct (exponentialVector z) (exponentialVector w)))
      (Complex.I • ((ξ 0 : ℂ) • R (0,0) + (ξ 1 : ℂ) • R (0,1))) 0

theorem originalQuadratureWeylTestFamily_checked : OriginalQuadratureWeylTestFamily :=
  ⟨exponential_product_total, original_quadrature_weyl_core⟩

/-- The SAME displacement reconstructs arbitrary off-diagonal dyads by a
convergent strong-vector integral. No bounded-operator Bochner integral is used. -/
def OriginalStrongWeylDyadReconstruction : Prop :=
  ∀ (z w : ℂ) (x : FockSpace ℕ),
    Integrable (fun p : ℝ × ℝ => displacementDyadWeight z w p •
      displacement (planeAmplitude p) x) ∧
    (∫ p : ℝ × ℝ, displacementDyadWeight z w p • displacement (planeAmplitude p) x) =
      (Real.pi : ℂ) • (inner ℂ (exponentialVector w) x • exponentialVector z)

theorem originalStrongWeylDyadReconstruction_checked : OriginalStrongWeylDyadReconstruction := by
  intro z w x
  refine ⟨displacement_dyad_integrand_integrable z w x, ?_⟩
  have h := congrArg (fun A : FockOperator ℕ => A x) (integrated_displacement_dyad_eq_rankOne z w)
  simpa only [integrated_displacement_dyad_apply, displacementDyadIntegrand,
    ContinuousLinearMap.smul_apply, rankOne_apply] using! h

/-- Exact reconstruction of every exponential matrix coefficient from the
literal original trace order, on ALL complex trace-class operators. -/
def OriginalAllInputCharacteristicReconstruction : Prop :=
  ∀ (T : FockTraceClass ℕ) (z w : ℂ),
    (∫ p : ℝ × ℝ, displacementDyadWeight z w p *
      fockTrace (T.val * displacement (planeAmplitude p))) =
      (Real.pi : ℂ) * inner ℂ (exponentialVector w) (T.val (exponentialVector z))

theorem originalAllInputCharacteristicReconstruction_checked : OriginalAllInputCharacteristicReconstruction := by
  intro T z w
  have h := characteristic_reconstructs_exponential_matrix T z w
  simpa only [displacementCharacteristic, bounded_pairing_apply, trace_cyclic] using! h

/-- No positivity, normalization, energy, Gaussianity, rank or centering premise. -/
def OriginalAllInputCharacteristicUniqueness : Prop :=
  ∀ T S : FockTraceClass ℕ,
    (∀ ξ : WeylSpace, fockTrace (T.val * weyl ξ) = fockTrace (S.val * weyl ξ)) → T = S

theorem originalAllInputCharacteristicUniqueness_checked : OriginalAllInputCharacteristicUniqueness := by
  intro T S h
  exact actual_weyl_characteristic_injective (funext h)

/-- The same action fixes the ENTIRE channel, including every reference extension. -/
def OriginalAllReferenceChannelUniqueness : Prop :=
  ∀ C D : FockChannel ℕ ℕ,
    (∀ (T : FockTraceClass ℕ) (ξ : WeylSpace),
      fockTrace ((C.map T).val * weyl ξ) = fockTrace ((D.map T).val * weyl ξ)) → C = D

theorem originalAllReferenceChannelUniqueness_checked : OriginalAllReferenceChannelUniqueness :=
  FockChannel.eq_of_actual_weyl_action

/-- Calibration on the original infinite-Kraus family; this is NOT the general
MS/QSI semigroup theorem. Both transmission endpoints and all joint inputs occur. -/
def OriginalSameKrausReferenceComposition : Prop :=
  ∀ (κ : Type) (η θ : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (T : FockTraceClass (ℕ × κ)),
    pureLoss η hη0 hη1 (pureLoss θ hθ0 hθ1 T) =
      pureLoss (η*θ) (mul_nonneg hη0 hθ0) (loss_parameter_product_le_one hη1 hθ0 hθ1) T

theorem originalSameKrausReferenceComposition_checked : OriginalSameKrausReferenceComposition :=
  fun κ η θ hη0 hη1 hθ0 hθ1 T => pure_loss_tensor_composition η θ hη0 hη1 hθ0 hθ1 κ T

end Mukanov.PaperSpecV31

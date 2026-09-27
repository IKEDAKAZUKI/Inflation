import Mukanov.Bosonic.PureLossWeyl
import Mukanov.Bosonic.PhysicalTimeDivisibility

/-! Independent source-facing contracts for review v30. Actual vectors,
unitaries and original channel outputs are conclusions, never constructor
fields supplied as assumptions. General MS/QSI realization, characteristic
uniqueness and the unbounded-quadrature generator bridge remain separate. -/
noncomputable section
namespace Mukanov.PaperSpecV30
open Mukanov.Bosonic InnerProductSpace
open Mukanov.Bosonic.FockTraceClass

/-- Literal original coefficients and Hilbert convergence. -/
def OriginalExponentialFamily : Prop :=
  ∀ z : ℂ,
    (∀ m : ℕ, exponentialVector z m = z^m / (Real.sqrt (m.factorial : ℝ) : ℂ)) ∧
    HasSum (fun m => (z^m / (Real.sqrt (m.factorial : ℝ) : ℂ)) •
      (ket m : FockSpace ℕ)) (exponentialVector z) ∧
    ‖exponentialVector z‖^2 = Real.exp (‖z‖^2)

theorem originalExponentialFamily_checked : OriginalExponentialFamily := by
  intro z
  exact ⟨fun _ => rfl, exponential_vector_hasSum z, exponential_vector_norm_sq z⟩

def OriginalExponentialKernelAndTotality : Prop :=
  (∀ w z : ℂ, inner ℂ (exponentialVector w) (exponentialVector z) = Complex.exp (star w*z)) ∧
  (Submodule.span ℂ (Set.range exponentialVector)).topologicalClosure = ⊤

theorem originalExponentialKernelAndTotality_checked : OriginalExponentialKernelAndTotality :=
  ⟨exponential_vector_inner, exponential_vector_total⟩

def OriginalConstructedDisplacement : Prop :=
  ∀ α : ℂ, ∃ U : FockSpace ℕ ≃ₗᵢ[ℂ] FockSpace ℕ,
    (∀ z : ℂ, U (exponentialVector z) =
      Complex.exp (-star α*α/2-star α*z) • exponentialVector (z+α)) ∧
    (∀ x : FockSpace ℕ, U x = displacement α x)

theorem originalConstructedDisplacement_checked : OriginalConstructedDisplacement := by
  intro α
  refine ⟨displacementUnitary α, ?_, fun _ => rfl⟩
  intro z
  exact displacement_exponential α z

def OriginalWeylConvention : Prop :=
  (∀ ξ ζ : WeylSpace, (weyl ξ).comp (weyl ζ) =
    Complex.exp (-Complex.I * ((ξ 0*ζ 1-ξ 1*ζ 0 : ℝ) : ℂ)/2) • weyl (ξ+ζ)) ∧
  (∀ ξ : WeylSpace, inner ℂ (ket 0 : FockSpace ℕ) (weyl ξ (ket 0)) =
    Complex.exp ((-‖ξ‖^2/4 : ℝ) : ℂ))

theorem originalWeylConvention_checked : OriginalWeylConvention :=
  ⟨weyl_comp, weyl_vacuum_expectation⟩

def OriginalStrongContinuity : Prop :=
  ∀ x : FockSpace ℕ, Continuous (fun ξ : WeylSpace => weyl ξ x)

theorem originalStrongContinuity_checked : OriginalStrongContinuity := weyl_strongly_continuous

def OriginalKrausExponentialAction : Prop :=
  ∀ (κ : Type) (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) (l : ℕ) (z : ℂ) (y : FockSpace κ),
    pureLossKraus η h0 h1 l (fockProduct (exponentialVector z) y) =
      (((Real.sqrt (1-η) : ℂ)*z)^l/(Real.sqrt (l.factorial : ℝ) : ℂ)) •
        fockProduct (exponentialVector ((Real.sqrt η : ℂ)*z)) y

theorem originalKrausExponentialAction_checked : OriginalKrausExponentialAction :=
  fun _ η h0 h1 l z y => pure_loss_kraus_exponential_product η h0 h1 l z y

def OriginalAbsoluteKrausDyads : Prop :=
  ∀ (κ : Type) (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) (u v : FockSpace (ℕ × κ)),
    Summable (fun l : ℕ => ‖sandwich (pureLossKraus η h0 h1 l)
      (pureLossKraus η h0 h1 l).adjoint (rankOneOp u v)‖)

theorem originalAbsoluteKrausDyads_checked : OriginalAbsoluteKrausDyads :=
  fun _ η h0 h1 u v => pure_loss_rankOne_absolute η h0 h1 u v

def OriginalSamePureLossDyad : Prop :=
  ∀ (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) (z w : ℂ),
    pureLossLocal η h0 h1 (rankOneOp (exponentialVector z) (exponentialVector w)) =
      Complex.exp ((1-η : ℂ)*z*star w) •
        rankOneOp (exponentialVector ((Real.sqrt η : ℂ)*z))
          (exponentialVector ((Real.sqrt η : ℂ)*w))

theorem originalSamePureLossDyad_checked : OriginalSamePureLossDyad :=
  pure_loss_local_exponential_dyad

def OriginalTraceNormDyadDensity : Prop :=
  (Submodule.span ℂ (Set.range (fun p : ℂ × ℂ =>
    rankOneOp (exponentialVector p.1) (exponentialVector p.2)))).topologicalClosure = ⊤

theorem originalTraceNormDyadDensity_checked : OriginalTraceNormDyadDensity :=
  exponential_dyads_total

/-- No premise on T; this is the original map and the literal manuscript trace order. -/
def OriginalAllInputPureLossWeyl : Prop :=
  ∀ (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) (ξ : WeylSpace) (T : FockTraceClass ℕ),
    fockTrace ((pureLossLocal η h0 h1 T).val * weyl ξ) =
      Complex.exp ((-(1-η)*‖ξ‖^2/4 : ℝ) : ℂ) *
        fockTrace (T.val * weyl (Real.sqrt η • ξ))

theorem originalAllInputPureLossWeyl_checked : OriginalAllInputPureLossWeyl :=
  pure_loss_weyl_trace_formula

def OriginalPhysicalTimeNoRevival : Prop :=
  ∀ (I : Set ℝ) (C : ℝ → FockChannel ℕ ℕ) (n : ℝ) (hn : 0 < n),
    (FockChannel.IsCPDivisibleOn I C →
      AntitoneOn (fun t => Real.log ‖FockChannel.sourceTMSVOutputPT (C t) n hn‖) I) ∧
    (∀ a ∈ I, ∀ b ∈ I, a ≤ b →
      Real.log ‖FockChannel.sourceTMSVOutputPT (C a) n hn‖ <
      Real.log ‖FockChannel.sourceTMSVOutputPT (C b) n hn‖ →
      ¬FockChannel.IsCPDivisibleOn I C)

theorem originalPhysicalTimeNoRevival_checked : OriginalPhysicalTimeNoRevival := by
  intro I C n hn
  exact ⟨fun h => FockChannel.source_tmsv_log_antitoneOn_of_cpDivisibleOn C h n hn,
    fun a ha b hb hab hg => FockChannel.source_tmsv_log_growth_not_cpDivisibleOn C ha hb hab n hn hg⟩

end Mukanov.PaperSpecV30

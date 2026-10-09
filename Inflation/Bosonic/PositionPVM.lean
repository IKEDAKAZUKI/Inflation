import Inflation.Bosonic.PositionCompleteness
import Inflation.Bosonic.RealL2Multipliers

/-! The actual sharp position PVM on the original Fock space.
Projection multiplication uses the separately proved coisometry identity. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open MeasureTheory InnerProductSpace Filter Topology
open scoped ENNReal ComplexOrder

def positionSpectralIntegral (m : ℝ → ℂ)
    (hm : AEStronglyMeasurable m (volume : Measure ℝ)) (K : ℝ) (hK : ∀ q, ‖m q‖ ≤ K) :
    FockOperator ℕ :=
  positionAnalysis.adjoint.comp ((realMultiplier m hm K hK).comp positionAnalysis)

def positionPVM (B : Set ℝ) (hB : MeasurableSet B) : FockOperator ℕ :=
  positionAnalysis.adjoint.comp ((realL2Projection B hB).comp positionAnalysis)

lemma position_coisometry_apply (f : PositionL2) : positionAnalysis (positionAnalysis.adjoint f)=f :=
  congrArg (fun L : PositionL2 →L[ℂ] PositionL2 => L f) position_analysis_coisometry

/-- Literal projection multiplication, on the same original Hilbert space. -/
theorem position_pvm_intersection (B C : Set ℝ) (hB : MeasurableSet B) (hC : MeasurableSet C) :
    (positionPVM B hB).comp (positionPVM C hC)=positionPVM (B ∩ C) (hB.inter hC) := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [positionPVM,ContinuousLinearMap.comp_apply,position_coisometry_apply]
  exact congrArg positionAnalysis.adjoint
    (congrArg (fun L : PositionL2 →L[ℂ] PositionL2 => L (positionAnalysis x))
      (real_projection_comp B C hB hC))

@[simp] theorem position_pvm_idempotent (B : Set ℝ) (hB : MeasurableSet B) :
    (positionPVM B hB).comp (positionPVM B hB)=positionPVM B hB := by
  simpa only [Set.inter_self] using position_pvm_intersection B B hB hB

@[simp] theorem position_pvm_adjoint (B : Set ℝ) (hB : MeasurableSet B) :
    (positionPVM B hB).adjoint=positionPVM B hB := by
  simp only [positionPVM,ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_adjoint,
    real_projection_adjoint,ContinuousLinearMap.comp_assoc]

theorem position_pvm_positive (B : Set ℝ) (hB : MeasurableSet B) : 0 ≤ positionPVM B hB := by
  have he : (positionPVM B hB).adjoint.comp (positionPVM B hB)=positionPVM B hB := by
    rw [position_pvm_adjoint,position_pvm_idempotent]
  rw [← he]
  exact (ContinuousLinearMap.nonneg_iff_isPositive _).mpr
    (ContinuousLinearMap.isPositive_adjoint_comp_self _)

@[simp] theorem position_pvm_univ : positionPVM Set.univ MeasurableSet.univ=1 := by
  simp only [positionPVM,real_projection_univ,ContinuousLinearMap.id_comp]
  exact position_analysis_adjoint_identity

lemma position_pvm_pairing (B : Set ℝ) (hB : MeasurableSet B) (x y : FockSpace ℕ) :
    inner ℂ x (positionPVM B hB y)=∫ q in B, inner ℂ (positionAnalysis x q) (positionAnalysis y q) := by
  simp only [positionPVM,ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right]
  exact real_projection_pairing B hB _ _

/-- Countable additivity is proved for all original Fock vectors. -/
theorem position_pvm_countably_additive (B : ℕ → Set ℝ) (hB : ∀ n, MeasurableSet (B n))
    (hd : Pairwise (fun i j => Disjoint (B i) (B j))) (x y : FockSpace ℕ) :
    HasSum (fun n => inner ℂ x (positionPVM (B n) (hB n) y))
      (inner ℂ x (positionPVM (⋃ n, B n) (MeasurableSet.iUnion hB) y)) := by
  simp_rw [position_pvm_pairing]
  exact hasSum_integral_iUnion hB hd
    (MeasureTheory.L2.integrable_inner (positionAnalysis x) (positionAnalysis y)).integrableOn

theorem position_pvm_complement (B : Set ℝ) (hB : MeasurableSet B) :
    positionPVM B hB + positionPVM Bᶜ hB.compl=1 := by
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  simp only [add_apply,inner_add_right,position_pvm_pairing]
  rw [integral_add_compl hB (MeasureTheory.L2.integrable_inner (positionAnalysis x) (positionAnalysis y)),
    ← MeasureTheory.L2.inner_def]
  exact positionAnalysisIsometry.inner_map_map x y

theorem position_pvm_le_one (B : Set ℝ) (hB : MeasurableSet B) : positionPVM B hB ≤ 1 := by
  have hp := position_pvm_positive Bᶜ hB.compl
  have hc := position_pvm_complement B hB
  have he : positionPVM Bᶜ hB.compl=1-positionPVM B hB := by rw [← hc]; abel
  rw [he] at hp
  exact sub_nonneg.mp hp

lemma position_spectral_pairing (m : ℝ → ℂ)
    (hm : AEStronglyMeasurable m (volume : Measure ℝ)) (K : ℝ) (hK : ∀ q, ‖m q‖ ≤ K)
    (x y : FockSpace ℕ) :
    inner ℂ x (positionSpectralIntegral m hm K hK y)=
      ∫ q : ℝ, m q * inner ℂ (positionAnalysis x q) (positionAnalysis y q) := by
  simp only [positionSpectralIntegral,ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right]
  exact real_multiplier_pairing m hm K hK _ _

end Inflation.Bosonic

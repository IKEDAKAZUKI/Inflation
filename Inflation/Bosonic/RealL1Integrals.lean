import Inflation.Bosonic.CharacteristicUniqueness
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-! State-weighted real-line L1 integrals and their faithful bounded pairings.
No value at a single outcome is used as a bounded functional on L2. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open MeasureTheory InnerProductSpace Filter Topology FockTraceClass
open scoped ENNReal

abbrev RealL1 (E : Type*) [NormedAddCommGroup E] := Lp E 1 (volume : Measure ℝ)

section Integrals
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [completeE : CompleteSpace E]

def realSetIntegral (B : Set ℝ) : RealL1 E →L[ℂ] E :=
  ({toFun := fun f => ∫ q in B, f q
    map_add' := by
      intro f g
      have he := integral_congr_ae ((Lp.coeFn_add f g).filter_mono (ae_restrict_le (s:=B)))
      simp only [Pi.add_apply] at he
      exact he.trans (integral_add (L1.integrable_coeFn f).integrableOn (L1.integrable_coeFn g).integrableOn)
    map_smul' := by
      intro c f
      have he := integral_congr_ae ((Lp.coeFn_smul c f).filter_mono (ae_restrict_le (s:=B)))
      simp only [Pi.smul_apply] at he
      exact he.trans (integral_smul c (fun q : ℝ => f q))} : RealL1 E →ₗ[ℂ] E).mkContinuous 1 (by
        intro f
        change ‖∫ q in B, f q‖ ≤ 1*‖f‖
        rw [one_mul,L1.norm_eq_integral_norm]
        exact (norm_integral_le_integral_norm _).trans
          (setIntegral_le_integral (L1.integrable_coeFn f).norm (Eventually.of_forall (fun q => norm_nonneg (f q)))))

omit completeE in
@[simp] lemma real_set_integral_apply [_completeE : CompleteSpace E] (B : Set ℝ) (f : RealL1 E) :
    realSetIntegral B f=∫ q in B, f q := rfl

/-- Equality of all state-weighted set integrals determines the L1 element. -/
theorem real_L1_ext_integrals (f g : RealL1 E)
    (h : ∀ B : Set ℝ, MeasurableSet B → realSetIntegral B f=realSetIntegral B g) : f=g := by
  apply Lp.ext
  exact Integrable.ae_eq_of_forall_setIntegral_eq f g (L1.integrable_coeFn f)
    (L1.integrable_coeFn g) (fun B hB _ => h B hB)

end Integrals

lemma trace_class_ext_bounded_pairing {ι : Type*} (S T : FockTraceClass ι)
    (h : ∀ A : FockOperator ι, boundedPairing A S=boundedPairing A T) : S=T := by
  apply FockTraceClass.ext
  apply operator_ext_ket
  intro j
  apply lp.ext
  funext i
  have hi := h (rankOne ℂ (ket j) (ket i))
  simpa only [rank_one_observable_pairing,ket_inner] using hi

/-- Weak operator pairings identify the full trace-class-valued L1 density. -/
theorem real_trace_L1_ext {κ : Type*} (f g : RealL1 (FockTraceClass κ))
    (h : ∀ (B : Set ℝ), MeasurableSet B → ∀ A : FockOperator κ,
      boundedPairing A (realSetIntegral B f)=boundedPairing A (realSetIntegral B g)) : f=g := by
  apply real_L1_ext_integrals
  intro B hB
  exact trace_class_ext_bounded_pairing _ _ (h B hB)

end Inflation.Bosonic

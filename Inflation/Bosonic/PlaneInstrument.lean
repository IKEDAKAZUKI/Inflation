import Inflation.Bosonic.PlaneFrameChannel

/-! Actual selective Kraus integrals are trace-class contractions. Their
normalization is nonselective and their additivity is in trace norm. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open MeasureTheory InnerProductSpace Filter Topology FockTraceClass
open scoped ENNReal ComplexOrder

def planeFrameInstrument {ι μ : Type*} (A : PlaneFrame ι μ) (B : Set (ℝ × ℝ)) :
    FockTraceClass ι →L[ℂ] FockTraceClass μ :=
  ({toFun := fun T => ∫ p in B, planeFrameTerm A p T,
    map_add' := by
      intro T S
      simp only [map_add]
      exact integral_add (plane_frame_integrable_bound A T).1.integrableOn
        (plane_frame_integrable_bound A S).1.integrableOn,
    map_smul' := by
      intro z T
      simp only [map_smul]
      exact integral_smul z (fun p : ℝ × ℝ => planeFrameTerm A p T)} :
    FockTraceClass ι →ₗ[ℂ] FockTraceClass μ).mkContinuous 1 (by
      intro T
      change ‖(∫ p in B, planeFrameTerm A p T)‖ ≤ 1*‖T‖
      have hI := (plane_frame_integrable_bound A T).1
      have hb := setIntegral_le_integral (s:=B) hI.norm
        (Eventually.of_forall (fun p => norm_nonneg (planeFrameTerm A p T)))
      simpa only [one_mul] using (norm_integral_le_integral_norm _).trans
        (hb.trans (plane_frame_integrable_bound A T).2))

@[simp] theorem plane_instrument_univ {ι μ : Type*} (A : PlaneFrame ι μ) (T : FockTraceClass ι) :
    planeFrameInstrument A Set.univ T=planeFrameMap A T := by
  change (∫ p in Set.univ, planeFrameTerm A p T)=(∫ p : ℝ × ℝ, planeFrameTerm A p T)
  rw [Measure.restrict_univ]

theorem plane_instrument_positive {ι μ : Type*} (A : PlaneFrame ι μ)
    (B : Set (ℝ × ℝ)) (T : FockTraceClass ι) (hT : 0 ≤ T.val) :
    0 ≤ (planeFrameInstrument A B T).val := by
  change 0 ≤ toOperator (∫ p in B, planeFrameTerm A p T)
  rw [← toOperator.integral_comp_comm (plane_frame_integrable_bound A T).1.integrableOn]
  exact integral_nonneg (fun p => sandwich_nonneg (A.op p) T hT)

/-- Additivity concerns the actual state-weighted trace-norm integral. -/
theorem plane_instrument_countably_additive {ι μ : Type*} (A : PlaneFrame ι μ)
    (B : ℕ → Set (ℝ × ℝ)) (hB : ∀ n, MeasurableSet (B n))
    (hd : Pairwise (fun i j => Disjoint (B i) (B j))) (T : FockTraceClass ι) :
    HasSum (fun n => planeFrameInstrument A (B n) T)
      (planeFrameInstrument A (⋃ n, B n) T) :=
  hasSum_integral_iUnion hB hd (plane_frame_integrable_bound A T).1.integrableOn

/-- The same selective instrument has positive extensions on every reference. -/
theorem plane_instrument_all_reference_positive {ι κ : Type*} (A : PlaneFrame ι ι)
    (B : Set (ℝ × ℝ)) (T : FockTraceClass (ι × κ)) (hT : 0 ≤ T.val) :
    0 ≤ (planeFrameInstrument (amplifiedPlaneFrame A κ) B T).val :=
  plane_instrument_positive _ B T hT

end Inflation.Bosonic

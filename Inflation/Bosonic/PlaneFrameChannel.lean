import Inflation.Bosonic.PlaneTraceIntegral
import Inflation.Bosonic.AmplifiedFrames

/-! The original continuous Kraus integral is a bounded trace-class channel.
All reference extensions are constructed by the same amplified operators. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open MeasureTheory InnerProductSpace Filter Topology FockTraceClass
open scoped ENNReal ComplexOrder

/-- The integral is defined after its trace-norm integrability is proved. -/
def planeFrameMap {ι μ : Type*} (A : PlaneFrame ι μ) :
    FockTraceClass ι →L[ℂ] FockTraceClass μ :=
  ({toFun := fun T => ∫ p : ℝ × ℝ, planeFrameTerm A p T,
    map_add' := by
      intro T S
      simp only [map_add]
      exact integral_add (plane_frame_integrable_bound A T).1 (plane_frame_integrable_bound A S).1,
    map_smul' := by
      intro z T
      simp only [map_smul]
      exact integral_smul z (fun p : ℝ × ℝ => planeFrameTerm A p T)} :
    FockTraceClass ι →ₗ[ℂ] FockTraceClass μ).mkContinuous 1 (by
      intro T
      exact (norm_integral_le_integral_norm _).trans
        (by simpa only [one_mul] using (plane_frame_integrable_bound A T).2))

theorem plane_frame_map_integral {ι μ : Type*} (A : PlaneFrame ι μ)
    (T : FockTraceClass ι) :
    planeFrameMap A T = ∫ p : ℝ × ℝ, planeFrameTerm A p T := rfl

@[simp] theorem plane_frame_map_rank_one {ι μ : Type*} (A : PlaneFrame ι μ)
    (x y : FockSpace ι) :
    planeFrameMap A (rankOneOp x y) =
      ∫ p : ℝ × ℝ, rankOneOp (A.op p x) (A.op p y) := by
  simp only [plane_frame_map_integral,plane_frame_term_rank_one]

theorem plane_frame_map_norm {ι μ : Type*} (A : PlaneFrame ι μ)
    (T : FockTraceClass ι) : ‖planeFrameMap A T‖ ≤ ‖T‖ :=
  (norm_integral_le_integral_norm _).trans (plane_frame_integrable_bound A T).2

/-- Positivity follows from actual positive sandwiches and the closed positive cone. -/
theorem plane_frame_map_positive {ι μ : Type*} (A : PlaneFrame ι μ)
    (T : FockTraceClass ι) (hT : 0 ≤ T.val) : 0 ≤ (planeFrameMap A T).val := by
  change 0 ≤ toOperator (∫ p : ℝ × ℝ, planeFrameTerm A p T)
  rw [← toOperator.integral_comp_comm (plane_frame_integrable_bound A T).1]
  exact integral_nonneg (fun p => sandwich_nonneg (A.op p) T hT)

/-- Complex off-diagonal inputs retain their exact original trace. -/
theorem plane_frame_map_trace {ι μ : Type*} (A : PlaneFrame ι μ)
    (T : FockTraceClass ι) : trace (planeFrameMap A T)=trace T := by
  have he : trace.comp (planeFrameMap A) = trace := by
    apply trace_map_ext_matrix_units
    intro i j
    simp only [ContinuousLinearMap.comp_apply,plane_frame_map_rank_one,rankOneOp_trace]
    rw [← trace.integral_comp_comm (plane_frame_rank_one_integrable A (ket i) (ket j))]
    simp only [rankOneOp_trace]
    exact plane_frame_inner_integral A (ket j) (ket i)
  exact congrArg (fun L : FockTraceClass ι →L[ℂ] ℂ => L T) he

/-- Compatibility holds on every input operator, including nonpositive dyads. -/
theorem plane_frame_reference_product {ι κ : Type*} (A : PlaneFrame ι ι)
    (y : FockSpace κ) (T : FockTraceClass ι) :
    planeFrameMap (amplifiedPlaneFrame A κ) (rightProduct y T) =
      rightProduct y (planeFrameMap A T) := by
  have he : (planeFrameMap (amplifiedPlaneFrame A κ)).comp (rightProduct y) =
      (rightProduct y).comp (planeFrameMap A) := by
    apply trace_map_ext_matrix_units
    intro i j
    simp only [ContinuousLinearMap.comp_apply,right_product_rankOne,plane_frame_map_rank_one,
      amplifiedPlaneFrame,fock_amplify_product]
    simpa only [right_product_rankOne] using
      (rightProduct y).integral_comp_comm (plane_frame_rank_one_integrable A (ket i) (ket j))
  exact congrArg (fun L : FockTraceClass ι →L[ℂ] FockTraceClass (ι × κ) => L T) he

/-- A constructed CPTP map on all complex trace-class inputs and all references. -/
def planeFrameChannel {ι : Type} (A : PlaneFrame ι ι) : FockChannel ι ι where
  map := planeFrameMap A
  positive := plane_frame_map_positive A
  trace_preserving := plane_frame_map_trace A
  tensor := fun κ => planeFrameMap (amplifiedPlaneFrame A κ)
  tensor_positive := fun κ => plane_frame_map_positive (amplifiedPlaneFrame A κ)
  tensor_trace := fun κ => plane_frame_map_trace (amplifiedPlaneFrame A κ)
  tensor_product := fun _κ => plane_frame_reference_product A

end Inflation.Bosonic

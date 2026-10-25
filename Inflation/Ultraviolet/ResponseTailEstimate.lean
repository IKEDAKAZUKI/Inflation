import Inflation.Ultraviolet.ContinuousStateChannel

/-!
# Pointwise response estimates from normalized tails

The local free rotation is removed before comparing the two responses.
The estimate uses the actual beam-splitter phase and preserves the ordering
of the normalized inverse and rotation factors.
-/
noncomputable section
set_option autoImplicit false
namespace Inflation
open Filter Topology Set MeasureTheory
open scoped Matrix.Norms.L2Operator

/-- A pointwise form of the response part of the UV periodicity estimate. -/
theorem response_period_error_of_inverse_bounds
    {d : UVKernelData} {a cK : ℝ} (h : UVHypotheses d a cK)
    (W F : ℝ → Mat4) (x : ℝ) {t et es : ℝ} (ht : a ≤ t)
    (hrestoreT : W t = restoredFundamental d.rawFrame F t)
    (hrestoreS : W (periodShift d.rInf t) =
      restoredFundamental d.rawFrame F (periodShift d.rInf t))
    (het : ‖(F t)⁻¹ - 1‖ ≤ et)
    (hes : ‖(F (periodShift d.rInf t))⁻¹ - 1‖ ≤ es)
    (hsmallT : ‖(F t)⁻¹ - 1‖ ≤ 1)
    (hsmallS : ‖(F (periodShift d.rInf t))⁻¹ - 1‖ ≤ 1) :
    |flowResponse W x (periodShift d.rInf t) - flowResponse W x t| ≤
      4 * ‖W x‖ ^ 2 * (es + et + d.epsTurn t / 2) := by
  let s := periodShift d.rInf t
  have hQt := preparationReducedFlow_norm d W F x t hsmallT
  have hQs := preparationReducedFlow_norm d W F x s hsmallS
  have hrot := bsRotation4_inverse_onePeriod h ht
  have hsum := ordered_rotation_sum_bound (W x) ((F s)⁻¹) ((F t)⁻¹)
    ((bsRotation4 (d.theta s))⁻¹) ((bsRotation4 (d.theta t))⁻¹)
    (orthogonal4_inverse_opNorm (BS4.rotation4_orthogonal _))
    (orthogonal4_inverse_opNorm (BS4.rotation4_orthogonal _))
  have hQsum : ‖preparationReducedFlow d W F x s + preparationReducedFlow d W F x t‖ ≤
      ‖W x‖ * (es + et + d.epsTurn t / 2) := by
    apply hsum.trans
    exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add hes het) hrot) (norm_nonneg _)
  have hdt := preparationReducedFlow_systemDet d W F x t hrestoreT
  have hds := preparationReducedFlow_systemDet d W F x s hrestoreS
  unfold flowResponse
  rw [← hds, ← hdt]
  apply (systemDet_antiperiodic_bound _ _).trans
  calc
    _ ≤ (2 * ‖W x‖ + 2 * ‖W x‖) *
        (‖W x‖ * (es + et + d.epsTurn t / 2)) :=
      mul_le_mul (add_le_add hQs hQt) hQsum (norm_nonneg _) (by positivity)
    _ = _ := by ring

end Inflation

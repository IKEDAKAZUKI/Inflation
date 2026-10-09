import Inflation.MukhanovSasaki.UVInstance

namespace Inflation
open Filter Topology Asymptotics
open scoped Matrix.Norms.L2Operator

/-- Exact envelope formula; these are certified majorants, not definitions
of the manuscript's supremum tails. -/
theorem msUVData_error_formula (r m2 xStar ell x : ℝ) :
    (msUVData r m2 xStar ell).epsUV x =
      (msPrimitiveConstant r + msRemainderConstant m2)/x := by
  unfold UVKernelData.epsUV msUVData
  ring

/-- Big-O for the canonical improper primitive of the actual rotated MS kernel. -/
theorem msUVData_primitive_isBigO (r m2 ell : ℝ) {xStar : ℝ} (hs : 0 < xStar) :
    (msUVData r m2 xStar ell).P =O[atTop] (fun x : ℝ => x⁻¹) := by
  apply Asymptotics.IsBigO.of_bound (msPrimitiveConstant r)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx)]
  simpa only [div_eq_mul_inv] using (msUVData_primitive r m2 ell hs hx).2.2

/-- The entropy-mass coefficient includes the turn-induced contribution. -/
noncomputable def msPhysicalUVData (r massRatio xStar ell : ℝ) : UVKernelData :=
  msUVData r (massRatio^2 + r^2) xStar ell

theorem msPhysicalUVData_rawGenerator (r massRatio xStar ell x : ℝ) :
    (msPhysicalUVData r massRatio xStar ell).rawGenerator x =
      msGenerator x r (massRatio^2 + r^2) := msUVData_rawGenerator _ _ _ _ _

theorem msPhysicalUVData_primitive_isBigO (r massRatio ell : ℝ)
    {xStar : ℝ} (hs : 0 < xStar) :
    (msPhysicalUVData r massRatio xStar ell).P =O[atTop] (fun x : ℝ => x⁻¹) :=
  msUVData_primitive_isBigO r (massRatio^2 + r^2) ell hs

end Inflation

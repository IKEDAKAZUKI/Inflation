import Mukanov.MS.ModelBoundary

namespace Mukanov
open Filter Topology Asymptotics
open scoped Matrix.Norms.L2Operator

lemma orthogonal_covariance_error {U : Mat4} (hU : U.transpose*U=1) (F : Mat4) :
    ‖symplecticVacuumCovariance (U*F)-(1/2 : ℝ) • (1 : Mat4)‖ ≤
      ‖F-1‖ + ‖F-1‖^2/2 := by
  have hu : U*U.transpose=1 := mul_eq_one_comm.mp hU
  have hs : symplecticVacuumCovariance (U*F) =
      U*symplecticVacuumCovariance F*U.transpose := by
    simp only [symplecticVacuumCovariance, Matrix.transpose_mul,
      Matrix.mul_smul, Matrix.smul_mul, mul_assoc]
  have hv : U*((1/2 : ℝ) • (1 : Mat4))*U.transpose = (1/2 : ℝ) • (1 : Mat4) := by
    simp only [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hu]
  have he : symplecticVacuumCovariance (U*F)-(1/2 : ℝ) • (1 : Mat4) =
      U*(symplecticVacuumCovariance F-(1/2 : ℝ) • (1 : Mat4))*U.transpose := by
    rw [Matrix.mul_sub, Matrix.sub_mul, ← hs, hv]
  rw [he]
  have hb := covariance_congruence_norm U (symplecticVacuumCovariance F-(1/2 : ℝ) • (1 : Mat4))
  rw [orthogonal4_opNorm hU, one_pow, one_mul] at hb
  apply hb.trans
  simpa only [add_zero, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
    norm_zero, mul_zero, symplecticVacuumCovariance] using covariance_near_identity_bound F 0

/-- The same raw, independently identified BD covariance has an inverse-scale tail. -/
theorem ms_bd_covariance_isBigO {r m2 xStar ell : ℝ}
    (hr : r ≠ 0) (he : 0 < ell) (hs : ell ≤ xStar) :
    (fun x => symplecticVacuumCovariance (msCanonicalW (m2 := m2) hr he hs x) -
      (1/2 : ℝ) • (1 : Mat4)) =O[atTop] (fun x : ℝ => x⁻¹) := by
  let d := msUVData r m2 xStar ell
  let F := msCanonicalF (m2 := m2) hr he hs
  let C := uvLinearConstant (msMultiplierConstant r m2 ell)
  have hf := msCanonicalF_spec (m2 := m2) hr he hs
  obtain ⟨b, _hb, hbound⟩ := hf.2.2.2
  have ht : Tendsto (fun x => ‖F x-1‖) atTop (𝓝 (0 : ℝ)) := by
    have hc : Tendsto (fun _ : ℝ => (1 : Mat4)) atTop (𝓝 (1 : Mat4)) := tendsto_const_nhds
    simpa only [sub_self, norm_zero] using (hf.1.sub hc).norm
  apply IsBigO.of_bound ((3/2 : ℝ)*C*(msPrimitiveConstant r+msRemainderConstant m2))
  filter_upwards [eventually_ge_atTop b, eventually_gt_atTop (msTailCutoff r ell),
    ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ)<1))] with x hxb hxa hsmall
  have hx : 0 < x := he.trans ((msTailCutoff_gt r ell).trans hxa)
  have hd : 0 ≤ ‖F x-1‖ := norm_nonneg _
  have hb := (hbound x hxb).1
  have henv : d.epsOsc x+d.epsRem x = (msPrimitiveConstant r+msRemainderConstant m2)/x := by
    dsimp [d, msUVData]
    ring
  change ‖F x-1‖ ≤ C*(d.epsOsc x+d.epsRem x) at hb
  rw [henv] at hb
  calc
    _ ≤ ‖F x-1‖+‖F x-1‖^2/2 :=
      orthogonal_covariance_error (uv_rawFrame_orthogonal d x) (F x)
    _ ≤ (3/2 : ℝ)*‖F x-1‖ := by nlinarith [mul_nonneg hd (sub_nonneg.mpr hsmall.le)]
    _ ≤ (3/2 : ℝ)*(C*((msPrimitiveConstant r+msRemainderConstant m2)/x)) :=
      mul_le_mul_of_nonneg_left hb (by norm_num)
    _ = _ := by
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx)]
      ring

end Mukanov

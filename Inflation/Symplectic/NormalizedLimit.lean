import Inflation.Symplectic.NormalizedFlow

namespace Inflation
open Filter Topology Set
open scoped Matrix.Norms.L2Operator

/-- Normalization gives the inverse limit without a smallness premise. -/
lemma normalized_symplectic_inverse_tendsto {F : ℝ → Mat4} {a : ℝ}
    (hs : ∀ x>a,IsPaperSymplectic (F x)) (ht : Tendsto F atTop (𝓝 (1:Mat4))) :
    Tendsto (fun x => (F x)⁻¹) atTop (𝓝 (1:Mat4)) := by
  have htr : Tendsto (fun x => (F x).transpose) atTop (𝓝 (1:Mat4)) := by
    simpa only [Function.comp_def,transpose4CLM_apply,Matrix.transpose_one] using
      (transpose4CLM.continuous.tendsto (1:Mat4)).comp ht
  have hh := ((tendsto_const_nhds : Tendsto (fun _ : ℝ => -omega4) atTop (𝓝 (-omega4))).mul htr).mul
    (tendsto_const_nhds : Tendsto (fun _ : ℝ => omega4) atTop (𝓝 omega4))
  have hi : Tendsto (fun x => -omega4*(F x).transpose*omega4) atTop (𝓝 (1:Mat4)) := by
    simpa only [mul_one,neg_mul,omega4_mul_self,neg_neg] using hh
  apply hi.congr'
  filter_upwards [eventually_gt_atTop a] with x hx
  exact (paperSymplectic_inverse_formula (hs x hx)).symm


end Inflation

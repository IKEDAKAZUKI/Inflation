import Inflation.Symplectic.InverseBounds
import Mathlib.Analysis.Calculus.MeanValue

namespace Inflation
open Filter Topology Set
open scoped Matrix.Norms.L2Operator

noncomputable def transpose4CLM : Mat4 →L[ℝ] Mat4 :=
  LinearMap.mkContinuous
    { toFun := Matrix.transpose
      map_add' := fun A B => Matrix.transpose_add A B
      map_smul' := fun c A => by simp }
    1 (fun A => by
      change ‖Matrix.transpose A‖ ≤ 1 * ‖A‖
      rw [one_mul, opNorm_transpose4])

@[simp] theorem transpose4CLM_apply (A : Mat4) : transpose4CLM A = A.transpose := rfl

/-- A normalized differentiable fundamental matrix preserves the symplectic
form because the derivative vanishes and its value at infinity is fixed.
Existence of F is not asserted by this theorem. -/
theorem normalized_fundamental_preserves_form
    {F K : ℝ → Mat4} {a : ℝ}
    (hF : ∀ x ∈ Ioi a, HasDerivAt F (K x * F x) x)
    (hK : ∀ x ∈ Ioi a, (K x).transpose * omega4 + omega4 * K x = 0)
    (hlim : Tendsto F atTop (𝓝 (1 : Mat4))) :
    ∀ x ∈ Ioi a, (F x).transpose * omega4 * F x = omega4 := by
  let J : ℝ → Mat4 := fun x => (F x).transpose * omega4 * F x
  have hd : ∀ x ∈ Ioi a, HasDerivAt J (0 : Mat4) x := by
    intro x hx
    have ht : HasDerivAt (fun y => (F y).transpose) (K x * F x).transpose x :=
      by simpa only [Function.comp_def, transpose4CLM_apply] using
        transpose4CLM.hasFDerivAt.comp_hasDerivAt x (hF x hx)
    have hj := (ht.mul_const omega4).mul (hF x hx)
    have halg : (K x * F x).transpose * omega4 * F x +
        (F x).transpose * omega4 * (K x * F x) = 0 := by
      rw [Matrix.transpose_mul]
      calc
        _ = (F x).transpose * ((K x).transpose * omega4 + omega4 * K x) * F x := by noncomm_ring
        _ = 0 := by rw [hK x hx]; simp
    change HasDerivAt ((fun y => (F y).transpose * omega4) * F) (0 : Mat4) x
    rw [halg] at hj
    exact hj
  have hc : ∀ x ∈ Ioi a, ∀ y ∈ Ioi a, J x = J y := by
    intro x hx y hy
    apply isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi a).isPreconnected
      (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hd z hz).deriv) hx hy
  have ht : Tendsto J atTop (𝓝 omega4) := by
    have htrans : Tendsto (fun x => (F x).transpose) atTop (𝓝 (1 : Mat4)) := by
      simpa only [Function.comp_def, transpose4CLM_apply, Matrix.transpose_one] using (transpose4CLM.continuous.tendsto (1 : Mat4)).comp hlim
    simpa [J] using (htrans.mul tendsto_const_nhds).mul hlim
  intro x hx
  have hconst : Tendsto J atTop (𝓝 (J x)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop a] with y hy
    exact hc x hx y hy
  exact tendsto_nhds_unique hconst ht

/-- The transpose convention is equivalent to the paper convention, with
invertibility derived rather than assumed. -/
theorem paperSymplectic_of_transpose_form {F : Mat4}
    (hF : F.transpose * omega4 * F = omega4) : IsPaperSymplectic F := by
  have hleft : (-omega4 * F.transpose * omega4) * F = 1 := by
    calc
      _ = -omega4 * (F.transpose * omega4 * F) := by noncomm_ring
      _ = 1 := by rw [hF, neg_mul, omega4_mul_self, neg_neg]
  have hright := mul_eq_one_comm.mp hleft
  have hmul := congrArg (fun A : Mat4 => A * omega4) hright
  have hex : (F * (-omega4 * F.transpose * omega4)) * omega4 = F * omega4 * F.transpose := by
    calc
      _ = -(F * omega4 * F.transpose) * (omega4 * omega4) := by noncomm_ring
      _ = _ := by rw [omega4_mul_self]; simp
  change F * omega4 * F.transpose = omega4
  simpa only [hex, one_mul] using hmul

theorem normalized_fundamental_symplectic
    {F K : ℝ → Mat4} {a : ℝ}
    (hF : ∀ x ∈ Ioi a, HasDerivAt F (K x * F x) x)
    (hK : ∀ x ∈ Ioi a, (K x).transpose * omega4 + omega4 * K x = 0)
    (hlim : Tendsto F atTop (𝓝 (1 : Mat4))) :
    ∀ x ∈ Ioi a, IsPaperSymplectic (F x) :=
  fun x hx => paperSymplectic_of_transpose_form (normalized_fundamental_preserves_form hF hK hlim x hx)

/-- Propagator constructed from a fundamental matrix. -/
noncomputable def fundamentalFlow (F : ℝ → Mat4) (x y : ℝ) : Mat4 := F x * (F y)⁻¹

theorem fundamentalFlow_hasDerivAt {F K : ℝ → Mat4} {x y : ℝ}
    (hF : HasDerivAt F (K x * F x) x) :
    HasDerivAt (fun z => fundamentalFlow F z y) (K x * fundamentalFlow F x y) x := by
  simpa only [fundamentalFlow, mul_assoc] using hF.mul_const ((F y)⁻¹)

theorem fundamentalFlow_same {F : ℝ → Mat4} {x : ℝ} (hF : IsUnit (F x)) :
    fundamentalFlow F x x = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hF)

theorem fundamentalFlow_comp {F : ℝ → Mat4} {x y z : ℝ} (hy : IsUnit (F y)) :
    fundamentalFlow F x y * fundamentalFlow F y z = fundamentalFlow F x z := by
  unfold fundamentalFlow
  rw [mul_assoc, ← mul_assoc ((F y)⁻¹), Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hy)]
  simp

end Inflation

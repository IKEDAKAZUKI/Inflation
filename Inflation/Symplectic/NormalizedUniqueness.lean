import Inflation.Symplectic.FundamentalEvolution

namespace Inflation
open Filter Topology Set
open scoped Matrix.Norms.L2Operator

/-- Normalization fixes the residual constant between fundamental matrices.
The domains may have different finite cutoffs. -/
theorem normalized_fundamental_unique {F G K : ℝ → Mat4} {a b : ℝ}
    (hF : ∀ x ∈ Ioi a, HasDerivAt F (K x * F x) x)
    (hG : ∀ x ∈ Ioi b, HasDerivAt G (K x * G x) x)
    (hK : ∀ x ∈ Ioi a, (K x).transpose * omega4 + omega4 * K x = 0)
    (htF : Tendsto F atTop (𝓝 (1 : Mat4)))
    (htG : Tendsto G atTop (𝓝 (1 : Mat4))) :
    ∀ x ∈ Ioi (max a b), F x = G x := by
  have hs := normalized_fundamental_symplectic hF hK htF
  have hax {x : ℝ} (hx : x ∈ Ioi (max a b)) : a < x := (le_max_left a b).trans_lt hx
  have hbx {x : ℝ} (hx : x ∈ Ioi (max a b)) : b < x := (le_max_right a b).trans_lt hx
  let J : ℝ → Mat4 := fun x => (F x)⁻¹ * G x
  have hd : ∀ x ∈ Ioi (max a b), HasDerivAt J (0 : Mat4) x := by
    intro x hx
    have hj := (symplectic_inverse_hasDerivAt hs (hax hx)
      (hF x (hax hx)) (hK x (hax hx))).mul (hG x (hbx hx))
    have he : -((F x)⁻¹ * K x) * G x + (F x)⁻¹ * (K x * G x) = 0 := by noncomm_ring
    change HasDerivAt ((fun y => (F y)⁻¹) * G) (0 : Mat4) x
    rw [he] at hj
    exact hj
  have hc : ∀ x ∈ Ioi (max a b), ∀ y ∈ Ioi (max a b), J x = J y := by
    intro x hx y hy
    exact isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi (max a b)).isPreconnected
      (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hd z hz).deriv) hx hy
  have htrans : Tendsto (fun x => (F x).transpose) atTop (𝓝 (1 : Mat4)) := by
    simpa only [Function.comp_def, transpose4CLM_apply, Matrix.transpose_one] using
      (transpose4CLM.continuous.tendsto (1 : Mat4)).comp htF
  have hi0 : Tendsto (fun x => -omega4 * (F x).transpose * omega4) atTop (𝓝 (1 : Mat4)) := by
    have h : Tendsto (fun x => -omega4 * (F x).transpose * omega4) atTop
        (𝓝 (-omega4 * (1:Mat4) * omega4)) :=
      (tendsto_const_nhds.mul htrans).mul tendsto_const_nhds
    simpa only [mul_one, neg_mul, omega4_mul_self, neg_neg] using h
  have hi : Tendsto (fun x => (F x)⁻¹) atTop (𝓝 (1 : Mat4)) := by
    apply hi0.congr'
    filter_upwards [eventually_gt_atTop a] with x hx
    exact (paperSymplectic_inverse_formula (hs x hx)).symm
  have ht : Tendsto J atTop (𝓝 (1 : Mat4)) := by
    simpa only [one_mul] using hi.mul htG
  intro x hx
  have hconst : Tendsto J atTop (𝓝 (J x)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (max a b)] with y hy
    exact hc x hx y hy
  have hJ : J x = 1 := tendsto_nhds_unique hconst ht
  have he := congrArg (fun A : Mat4 => F x * A) hJ
  change F x * ((F x)⁻¹ * G x) = F x * 1 at he
  rw [← mul_assoc, paperSymplectic_mul_inv (hs x (hax hx)), one_mul, mul_one] at he
  exact he.symm

end Inflation

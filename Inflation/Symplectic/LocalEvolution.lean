import Inflation.Symplectic.FundamentalEvolution

namespace Inflation
open Set Filter Topology
open scoped Matrix.Norms.L2Operator

/-- Local inverse differentiation on any open domain. -/
theorem symplectic_inverse_hasDerivAt_on_open {F K : ℝ → Mat4} {s : Set ℝ} {x : ℝ}
    (ho : IsOpen s) (hs : ∀ y ∈ s, IsPaperSymplectic (F y)) (hx : x ∈ s)
    (hF : HasDerivAt F (K x * F x) x)
    (hK : (K x).transpose * omega4 + omega4 * K x = 0) :
    HasDerivAt (fun y => (F y)⁻¹) (-((F x)⁻¹ * K x)) x := by
  have ht : HasDerivAt (fun y => (F y).transpose) (K x * F x).transpose x := by
    simpa only [Function.comp_def, transpose4CLM_apply] using
      transpose4CLM.hasFDerivAt.comp_hasDerivAt x hF
  have hj := (ht.const_mul (-omega4)).mul_const omega4
  have hk : (K x).transpose * omega4 = -(omega4 * K x) := eq_neg_of_add_eq_zero_left hK
  have he : -omega4 * (K x * F x).transpose * omega4 = -((F x)⁻¹ * K x) := by
    rw [Matrix.transpose_mul]
    calc
      _ = (-omega4 * (F x).transpose) * ((K x).transpose * omega4) := by noncomm_ring
      _ = -((-omega4 * (F x).transpose * omega4) * K x) := by rw [hk]; noncomm_ring
      _ = _ := by rw [← paperSymplectic_inverse_formula (hs x hx)]
  rw [he] at hj
  apply hj.congr_of_eventuallyEq
  filter_upwards [ho.mem_nhds hx] with y hy
  exact paperSymplectic_inverse_formula (hs y hy)

/-- Solutions agreeing at one interior point agree on an open convex domain. -/
theorem fundamental_solutions_eq_on_open {F G K : ℝ → Mat4} {s : Set ℝ} {y : ℝ}
    (ho : IsOpen s) (hc : Convex ℝ s)
    (hF : ∀ x ∈ s, HasDerivAt F (K x * F x) x)
    (hG : ∀ x ∈ s, HasDerivAt G (K x * G x) x)
    (hs : ∀ x ∈ s, IsPaperSymplectic (F x))
    (hK : ∀ x ∈ s, (K x).transpose * omega4 + omega4 * K x = 0)
    (hy : y ∈ s) (hi : G y = F y) : ∀ x ∈ s, G x = F x := by
  let J : ℝ → Mat4 := fun x => (F x)⁻¹ * G x
  have hd : ∀ x ∈ s, HasDerivAt J (0:Mat4) x := by
    intro x hx
    have hj := (symplectic_inverse_hasDerivAt_on_open ho hs hx (hF x hx) (hK x hx)).mul (hG x hx)
    have he : -((F x)⁻¹*K x)*G x+(F x)⁻¹*(K x*G x)=0 := by noncomm_ring
    change HasDerivAt ((fun x => (F x)⁻¹)*G) (0:Mat4) x
    rw [he] at hj
    exact hj
  intro x hx
  have he : J x = J y := ho.is_const_of_deriv_eq_zero hc.isPreconnected
    (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hd z hz).deriv) hx hy
  have hjy : J y = 1 := by change (F y)⁻¹*G y=1; rw [hi,paperSymplectic_inv_mul (hs y hy)]
  rw [hjy] at he
  have hh := congrArg (fun A : Mat4 => F x * A) he
  change F x*((F x)⁻¹*G x)=F x*1 at hh
  rwa [← mul_assoc,paperSymplectic_mul_inv (hs x hx),one_mul,mul_one] at hh

theorem paperSymplectic_inverse {S : Mat4} (hS : IsPaperSymplectic S) : IsPaperSymplectic S⁻¹ := by
  change S⁻¹*omega4*(S⁻¹).transpose=omega4
  calc
    _ = S⁻¹*(S*omega4*S.transpose)*(S⁻¹).transpose := by rw [hS]
    _ = (S⁻¹*S)*omega4*(S⁻¹*S).transpose := by rw [Matrix.transpose_mul]; noncomm_ring
    _ = omega4 := by rw [paperSymplectic_inv_mul hS]; simp

end Inflation

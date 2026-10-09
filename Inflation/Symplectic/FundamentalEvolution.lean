import Inflation.Symplectic.NormalizedFlow

namespace Inflation
open Filter Topology Set
open scoped Matrix.Norms.L2Operator

/-- Both inverse identities follow from symplecticity. -/
theorem paperSymplectic_mul_inv {S : Mat4} (hS : IsPaperSymplectic S) :
    S * S⁻¹ = 1 := by
  rw [paperSymplectic_inverse_formula hS]
  calc
    _ = -(S * omega4 * S.transpose) * omega4 := by noncomm_ring
    _ = 1 := by rw [hS, neg_mul, omega4_mul_self, neg_neg]

theorem paperSymplectic_inv_mul {S : Mat4} (hS : IsPaperSymplectic S) :
    S⁻¹ * S = 1 := mul_eq_one_comm.mp (paperSymplectic_mul_inv hS)

theorem paperSymplectic_transpose_form {S : Mat4} (hS : IsPaperSymplectic S) :
    S.transpose * omega4 * S = omega4 := by
  have h := congrArg (fun A : Mat4 => omega4 * A) (paperSymplectic_inv_mul hS)
  rw [paperSymplectic_inverse_formula hS] at h
  have he : omega4 * ((-omega4 * S.transpose * omega4) * S) =
      S.transpose * omega4 * S := by
    calc
      _ = -(omega4 * omega4) * (S.transpose * omega4 * S) := by noncomm_ring
      _ = _ := by rw [omega4_mul_self]; simp
  simpa only [he, mul_one] using h

theorem paperSymplectic_mul {S T : Mat4}
    (hS : IsPaperSymplectic S) (hT : IsPaperSymplectic T) :
    IsPaperSymplectic (S * T) := by
  change (S * T) * omega4 * (S * T).transpose = omega4
  rw [Matrix.transpose_mul]
  calc
    _ = S * (T * omega4 * T.transpose) * S.transpose := by noncomm_ring
    _ = omega4 := by rw [hT, hS]

/-- The inverse derivative is obtained from the symplectic inverse formula. -/
theorem symplectic_inverse_hasDerivAt {F K : ℝ → Mat4} {a x : ℝ}
    (hsp : ∀ y ∈ Ioi a, IsPaperSymplectic (F y)) (hx : a < x)
    (hF : HasDerivAt F (K x * F x) x)
    (hK : (K x).transpose * omega4 + omega4 * K x = 0) :
    HasDerivAt (fun y => (F y)⁻¹) (-((F x)⁻¹ * K x)) x := by
  have ht : HasDerivAt (fun y => (F y).transpose) (K x * F x).transpose x := by
    simpa only [Function.comp_def, transpose4CLM_apply] using
      transpose4CLM.hasFDerivAt.comp_hasDerivAt x hF
  have hj := (ht.const_mul (-omega4)).mul_const omega4
  have hk : (K x).transpose * omega4 = -(omega4 * K x) :=
    eq_neg_of_add_eq_zero_left hK
  have he : -omega4 * (K x * F x).transpose * omega4 =
      -((F x)⁻¹ * K x) := by
    rw [Matrix.transpose_mul]
    calc
      _ = (-omega4 * (F x).transpose) * ((K x).transpose * omega4) := by noncomm_ring
      _ = -((-omega4 * (F x).transpose * omega4) * K x) := by rw [hk]; noncomm_ring
      _ = _ := by rw [← paperSymplectic_inverse_formula (hsp x hx)]
  rw [he] at hj
  apply hj.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
  exact paperSymplectic_inverse_formula (hsp y hy)

/-- An actual solution of the Hamiltonian ODE equals the constructed flow.
The flow identity is a conclusion, not an input assumption. -/
theorem fundamentalFlow_eq_of_ode {F K G : ℝ → Mat4} {a y : ℝ}
    (hF : ∀ x ∈ Ioi a, HasDerivAt F (K x * F x) x)
    (hsp : ∀ x ∈ Ioi a, IsPaperSymplectic (F x))
    (hK : ∀ x ∈ Ioi a, (K x).transpose * omega4 + omega4 * K x = 0)
    (hG : ∀ x ∈ Ioi a, HasDerivAt G (K x * G x) x)
    (hy : a < y) (hinit : G y = 1) :
    ∀ x ∈ Ioi a, G x = fundamentalFlow F x y := by
  let J : ℝ → Mat4 := fun x => (F x)⁻¹ * G x
  have hd : ∀ x ∈ Ioi a, HasDerivAt J (0 : Mat4) x := by
    intro x hx
    have hj := (symplectic_inverse_hasDerivAt hsp hx (hF x hx) (hK x hx)).mul (hG x hx)
    have he : -((F x)⁻¹ * K x) * G x + (F x)⁻¹ * (K x * G x) = 0 := by noncomm_ring
    change HasDerivAt ((fun y => (F y)⁻¹) * G) (0 : Mat4) x
    rw [he] at hj
    exact hj
  have hc : ∀ x ∈ Ioi a, J x = J y := by
    intro x hx
    exact isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi a).isPreconnected
      (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hd z hz).deriv) hx hy
  intro x hx
  calc
    G x = F x * ((F x)⁻¹ * G x) := by
      rw [← mul_assoc, paperSymplectic_mul_inv (hsp x hx), one_mul]
    _ = F x * ((F y)⁻¹ * G y) := congrArg (fun A : Mat4 => F x * A) (hc x hx)
    _ = fundamentalFlow F x y := by rw [hinit, mul_one]; rfl

/-- Existence and uniqueness of the initial-value evolution on the domain
of a normalized fundamental matrix. -/
theorem normalized_fundamental_initial_value {F K : ℝ → Mat4} {a y : ℝ}
    (hF : ∀ x ∈ Ioi a, HasDerivAt F (K x * F x) x)
    (hK : ∀ x ∈ Ioi a, (K x).transpose * omega4 + omega4 * K x = 0)
    (hlim : Tendsto F atTop (𝓝 (1 : Mat4))) (hy : a < y) :
    fundamentalFlow F y y = 1 ∧
      (∀ x ∈ Ioi a, HasDerivAt (fun z => fundamentalFlow F z y)
        (K x * fundamentalFlow F x y) x) ∧
      (∀ G : ℝ → Mat4,
        (∀ x ∈ Ioi a, HasDerivAt G (K x * G x) x) → G y = 1 →
        ∀ x ∈ Ioi a, G x = fundamentalFlow F x y) := by
  have hs := normalized_fundamental_symplectic hF hK hlim
  refine ⟨paperSymplectic_mul_inv (hs y hy), ?_, ?_⟩
  · intro x hx
    exact fundamentalFlow_hasDerivAt (hF x hx)
  · intro G hG hi
    exact fundamentalFlow_eq_of_ode hF hs hK hG hy hi

end Inflation

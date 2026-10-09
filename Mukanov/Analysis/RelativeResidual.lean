import Mukanov.Analysis.CovarianceResidualBound
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.ODE.Gronwall

/-! Relative residual of the ORIGINAL matrix ODE. Invertibility, initial
mismatch and a proved residual enclosure are explicit certificate inputs. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mukanov
open Set Filter Topology
open scoped Matrix.Norms.L2Operator

theorem matrix_inverse_hasDerivAt {A : ℝ → Mat4} {A' : Mat4} {x : ℝ}
    (hA : HasDerivAt A A' x) (hinv : Matrix.det (A x) ≠ 0) :
    HasDerivAt (fun t => (A t)⁻¹) (-((A x)⁻¹*A'*(A x)⁻¹)) x := by
  let u : Mat4ˣ := ⟨A x,(A x)⁻¹,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hinv),
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hinv)⟩
  have h := (hasFDerivAt_ringInverse (𝕜 := ℝ) u).comp_hasDerivAt x hA
  change HasDerivAt (fun t => Ring.inverse (A t)) (-((A x)⁻¹*A'*(A x)⁻¹)) x at h
  simpa only [Matrix.nonsing_inv_eq_ringInverse] using h

/-- E=A^{-1}F obeys E'=-A^{-1} R E with R=A'-KA. -/
theorem original_relative_residual_ode {F A : ℝ → Mat4} {K R : Mat4} {x : ℝ}
    (hF : HasDerivAt F (K*F x) x) (hA : HasDerivAt A (K*A x+R) x)
    (hinv : Matrix.det (A x) ≠ 0) :
    HasDerivAt (fun t => (A t)⁻¹*F t) (-((A x)⁻¹*R)*((A x)⁻¹*F x)) x := by
  have hd := (matrix_inverse_hasDerivAt hA hinv).mul hF
  have ha := Matrix.mul_nonsing_inv (A x) (isUnit_iff_ne_zero.mpr hinv)
  have he : -((A x)⁻¹*(K*A x+R)*(A x)⁻¹)*F x+(A x)⁻¹*(K*F x)=
      (-((A x)⁻¹*R))*((A x)⁻¹*F x) := by
    calc
      _ = -((A x)⁻¹*K*(A x*(A x)⁻¹)*F x)-
        (A x)⁻¹*R*(A x)⁻¹*F x+(A x)⁻¹*K*F x := by noncomm_ring
      _ = _ := by rw [ha]; noncomm_ring
  rw [he] at hd
  exact hd

theorem gronwall_relative_expression (delta q t : ℝ) :
    gronwallBound delta q q t=(1+delta)*Real.exp (q*t)-1 := by
  by_cases hq : q=0
  · subst q
    simp [gronwallBound]
  · simp only [gronwallBound,hq,if_false,div_self hq,one_mul]
    ring

/-- A constant residual enclosure on each finite cell gives a rigorous
relative and absolute error. No approximation is accepted from symplecticity alone. -/
theorem original_relative_residual_bound (F A K R : ℝ → Mat4)
    (a b q delta : ℝ)
    (hF : ∀ x ∈ Icc a b, HasDerivAt F (K x*F x) x)
    (hA : ∀ x ∈ Icc a b, HasDerivAt A (K x*A x+R x) x)
    (hinv : ∀ x ∈ Icc a b, Matrix.det (A x) ≠ 0)
    (hres : ∀ x ∈ Icc a b, ‖(A x)⁻¹*R x‖ ≤ q)
    (hinit : ‖(A a)⁻¹*F a-1‖ ≤ delta) :
    ∀ x ∈ Icc a b,
      ‖(A x)⁻¹*F x-1‖ ≤ (1+delta)*Real.exp (q*(x-a))-1 ∧
      ‖F x-A x‖ ≤ ‖A x‖*((1+delta)*Real.exp (q*(x-a))-1) := by
  let D := fun x => (A x)⁻¹*F x-(1:Mat4)
  let C := fun x => -((A x)⁻¹*R x)
  have hd (x : ℝ) (hx : x ∈ Icc a b) : HasDerivAt D (C x*D x+C x) x := by
    have hh := (original_relative_residual_ode (hF x hx) (hA x hx) (hinv x hx)).sub_const (1:Mat4)
    have he : -((A x)⁻¹*R x)*((A x)⁻¹*F x)=C x*D x+C x := by dsimp [C,D]; noncomm_ring
    rw [he] at hh
    exact hh
  have hc (x : ℝ) (hx : x ∈ Icc a b) : ‖C x‖ ≤ q := by
    simpa only [C,norm_neg] using hres x hx
  have hbnd := norm_le_gronwallBound_of_norm_deriv_right_le
    (show ContinuousOn D (Icc a b) from fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x ⟨hx.1,hx.2.le⟩).hasDerivWithinAt)
    hinit (fun x hx => show ‖C x*D x+C x‖ ≤ q*‖D x‖+q from by
      calc
        _ ≤ ‖C x*D x‖+‖C x‖ := norm_add_le _ _
        _ ≤ ‖C x‖*‖D x‖+‖C x‖ := add_le_add (norm_mul_le _ _) le_rfl
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (hc x ⟨hx.1,hx.2.le⟩) (norm_nonneg _))
          (hc x ⟨hx.1,hx.2.le⟩))
  intro x hx
  have hr := hbnd x hx
  rw [gronwall_relative_expression] at hr
  refine ⟨hr,?_⟩
  have he : F x-A x=A x*D x := by
    dsimp [D]
    rw [mul_sub,← mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hinv x hx))]
    simp
  rw [he]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hr (norm_nonneg _))

/-- The same original state covariance inherits the certified propagator error. -/
theorem original_residual_covariance_bound (F A K R : ℝ → Mat4)
    (Sigma : Mat4) (a b q delta : ℝ)
    (hF : ∀ x ∈ Icc a b, HasDerivAt F (K x*F x) x)
    (hA : ∀ x ∈ Icc a b, HasDerivAt A (K x*A x+R x) x)
    (hinv : ∀ x ∈ Icc a b, Matrix.det (A x) ≠ 0)
    (hres : ∀ x ∈ Icc a b, ‖(A x)⁻¹*R x‖ ≤ q)
    (hinit : ‖(A a)⁻¹*F a-1‖ ≤ delta) :
    ∀ x ∈ Icc a b,
      let epsilon := ‖A x‖*((1+delta)*Real.exp (q*(x-a))-1)
      ‖F x*Sigma*(F x).transpose-A x*Sigma*(A x).transpose‖ ≤
        ‖Sigma‖*epsilon*(2*‖A x‖+epsilon) := by
  intro x hx
  exact original_covariance_error_bound _ _ _ _
    (original_relative_residual_bound F A K R a b q delta hF hA hinv hres hinit x hx).2

end Mukanov

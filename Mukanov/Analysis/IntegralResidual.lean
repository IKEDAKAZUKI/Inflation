import Mukanov.Analysis.RelativeResidual
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Integral-envelope residual estimates for the original matrix equation.
The envelope is a proved input about the original residual. No numerical
trajectory or quoted decimal is certified by this theorem alone. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mukanov
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator

/-- Norm comparison using a differentiable accumulated envelope. The target
norm need not be differentiable, including at zero or repeated singular values. -/
theorem norm_le_integrated_envelope {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f f' : ℝ → E) (theta q : ℝ → ℝ) (a b delta : ℝ)
    (hf : ContinuousOn f (Icc a b))
    (hdf : ∀ x ∈ Ico a b, HasDerivWithinAt f (f' x) (Ici x) x)
    (htheta : ∀ x, HasDerivAt theta (q x) x) (htheta0 : theta a=0)
    (hinit : ‖f a‖ ≤ delta)
    (hbound : ∀ x ∈ Ico a b, ‖f' x‖ ≤ q x*(‖f x‖+1)) :
    ∀ x ∈ Icc a b, ‖f x‖ ≤ (1+delta)*Real.exp (theta x)-1 := by
  have hd : 0 ≤ delta := (norm_nonneg _).trans hinit
  let B := fun e x => (1+delta)*Real.exp (theta x+e*(x-a))-1
  have hB (e x : ℝ) : HasDerivAt (B e)
      ((q x+e)*((1+delta)*Real.exp (theta x+e*(x-a)))) x := by
    have h := ((((htheta x).add (((hasDerivAt_id x).sub_const a).const_mul e)).exp).const_mul (1+delta)).sub_const 1
    convert! h using 1 <;> simp only [B,Pi.add_apply,id_eq,mul_one] <;> ring
  have hstrict : ∀ x ∈ Icc a b, ∀ e ∈ Ioi (0:ℝ), ‖f x‖ ≤ B e x := by
    intro x hx e he
    apply image_le_of_liminf_slope_right_lt_deriv_boundary
      (continuous_norm.comp_continuousOn hf)
      (fun t ht _r hr => (hdf t ht).liminf_right_slope_norm_le hr)
    · simpa [B,htheta0] using hinit
    · exact hB e
    · intro t ht heq
      have hg : 0<(1+delta)*Real.exp (theta t+e*(t-a)) :=
        mul_pos (by linarith) (Real.exp_pos _)
      have hb := hbound t ht
      change ‖f t‖=B e t at heq
      rw [heq] at hb
      dsimp [B] at hb
      nlinarith [mul_pos he hg]
    · exact hx
  intro x hx
  have hc : Continuous (fun e : ℝ => B e x) := by
    dsimp [B]
    fun_prop
  have hlim : ‖f x‖ ≤ B 0 x := by
    convert! continuousWithinAt_const.closure_le _ _ (hstrict x hx)
    · simp only [closure_Ioi,self_mem_Ici]
    · exact hc.continuousWithinAt
  simpa only [B,zero_mul,add_zero] using hlim

/-- Exact integral of a continuous envelope, with the original lower endpoint. -/
theorem norm_le_integral_envelope {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f f' : ℝ → E) (q : ℝ → ℝ) (a b delta : ℝ)
    (hf : ContinuousOn f (Icc a b))
    (hdf : ∀ x ∈ Ico a b, HasDerivWithinAt f (f' x) (Ici x) x)
    (hq : Continuous q) (hinit : ‖f a‖ ≤ delta)
    (hbound : ∀ x ∈ Ico a b, ‖f' x‖ ≤ q x*(‖f x‖+1)) :
    ∀ x ∈ Icc a b, ‖f x‖ ≤ (1+delta)*Real.exp (∫ t in a..x,q t)-1 :=
  norm_le_integrated_envelope f f' (fun x => ∫ t in a..x,q t) q a b delta hf hdf
    (fun x => intervalIntegral.integral_hasDerivAt_right (hq.intervalIntegrable a x)
      hq.stronglyMeasurable.stronglyMeasurableAtFilter hq.continuousAt)
    (by simp) hinit hbound

/-- The original relative error uses the integral of its time-dependent
residual bound, retaining initial mismatch and the same matrix solution F. -/
theorem original_relative_residual_integral_bound (F A K R : ℝ → Mat4)
    (q : ℝ → ℝ) (a b delta : ℝ) (hq : Continuous q)
    (hF : ∀ x ∈ Icc a b, HasDerivAt F (K x*F x) x)
    (hA : ∀ x ∈ Icc a b, HasDerivAt A (K x*A x+R x) x)
    (hinv : ∀ x ∈ Icc a b, Matrix.det (A x) ≠ 0)
    (hres : ∀ x ∈ Icc a b, ‖(A x)⁻¹*R x‖ ≤ q x)
    (hinit : ‖(A a)⁻¹*F a-1‖ ≤ delta) :
    ∀ x ∈ Icc a b,
      ‖(A x)⁻¹*F x-1‖ ≤ (1+delta)*Real.exp (∫ t in a..x,q t)-1 ∧
      ‖F x-A x‖ ≤ ‖A x‖*((1+delta)*Real.exp (∫ t in a..x,q t)-1) := by
  let D := fun x => (A x)⁻¹*F x-(1:Mat4)
  let C := fun x => -((A x)⁻¹*R x)
  have hd (x : ℝ) (hx : x ∈ Icc a b) : HasDerivAt D (C x*D x+C x) x := by
    have hh := (original_relative_residual_ode (hF x hx) (hA x hx) (hinv x hx)).sub_const (1:Mat4)
    have he : -((A x)⁻¹*R x)*((A x)⁻¹*F x)=C x*D x+C x := by dsimp [C,D]; noncomm_ring
    rw [he] at hh
    exact hh
  have hc (x : ℝ) (hx : x ∈ Icc a b) : ‖C x‖ ≤ q x := by
    simpa only [C,norm_neg] using hres x hx
  have hbnd := norm_le_integral_envelope D (fun x => C x*D x+C x) q a b delta
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x ⟨hx.1,hx.2.le⟩).hasDerivWithinAt) hq hinit
    (fun x hx => by
      calc
        ‖C x*D x+C x‖ ≤ ‖C x*D x‖+‖C x‖ := norm_add_le _ _
        _ ≤ ‖C x‖*‖D x‖+‖C x‖ := add_le_add (norm_mul_le _ _) le_rfl
        _ ≤ q x*‖D x‖+q x := add_le_add
          (mul_le_mul_of_nonneg_right (hc x ⟨hx.1,hx.2.le⟩) (norm_nonneg _))
          (hc x ⟨hx.1,hx.2.le⟩)
        _ = q x*(‖D x‖+1) := by ring)
  intro x hx
  have hr := hbnd x hx
  refine ⟨hr,?_⟩
  have he : F x-A x=A x*D x := by
    dsimp [D]
    rw [mul_sub,← mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hinv x hx))]
    simp
  rw [he]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hr (norm_nonneg _))

/-- Input covariance uncertainty is propagated with the same original flow error. -/
theorem original_integral_residual_covariance_bound (F A K R : ℝ → Mat4)
    (Sigma SigmaHat : Mat4) (q : ℝ → ℝ) (a b delta eta : ℝ) (hq : Continuous q)
    (hF : ∀ x ∈ Icc a b, HasDerivAt F (K x*F x) x)
    (hA : ∀ x ∈ Icc a b, HasDerivAt A (K x*A x+R x) x)
    (hinv : ∀ x ∈ Icc a b, Matrix.det (A x) ≠ 0)
    (hres : ∀ x ∈ Icc a b, ‖(A x)⁻¹*R x‖ ≤ q x)
    (hinit : ‖(A a)⁻¹*F a-1‖ ≤ delta) (hSigma : ‖Sigma-SigmaHat‖ ≤ eta) :
    ∀ x ∈ Icc a b,
      let epsilon := ‖A x‖*((1+delta)*Real.exp (∫ t in a..x,q t)-1)
      ‖F x*Sigma*(F x).transpose-A x*SigmaHat*(A x).transpose‖ ≤
        ‖Sigma‖*epsilon*(2*‖A x‖+epsilon)+‖A x‖^2*eta := by
  intro x hx
  exact original_covariance_and_input_error _ _ _ _ _ _
    (original_relative_residual_integral_bound F A K R q a b delta hq hF hA hinv hres hinit x hx).2 hSigma

end Mukanov

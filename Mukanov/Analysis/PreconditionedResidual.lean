import Mukanov.Analysis.RelativeResidual

/-! A checked approximate left inverse supplies the inverse and residual
premises of the original ODE enclosure. Matrix norms remain spectral. -/
noncomputable section
set_option autoImplicit false
namespace Mukanov
open Set
open scoped Matrix.Norms.L2Operator

theorem preconditioner_determinant_ne_zero (P B : Mat4) {rho : ℝ}
    (hdef : ‖1-B*P‖ ≤ rho) (hrho : rho<1) : Matrix.det P ≠ 0 := by
  have hu : IsUnit (B*P) := by
    simpa only [sub_sub_cancel] using
      (isUnit_one_sub_of_norm_lt_one (hdef.trans_lt hrho) : IsUnit (1-(1-B*P)))
  have hd : Matrix.det (B*P) ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det (B*P)).mp hu)
  rw [Matrix.det_mul] at hd
  exact (mul_ne_zero_iff.mp hd).2

theorem preconditioned_inverse_norm (C : Mat4) {rho : ℝ}
    (hdef : ‖1-C‖ ≤ rho) (hrho : rho<1) : ‖C⁻¹‖ ≤ 1/(1-rho) := by
  have hu : IsUnit C := by
    simpa only [sub_sub_cancel] using
      (isUnit_one_sub_of_norm_lt_one (hdef.trans_lt hrho) : IsUnit (1-(1-C)))
  have hd := (Matrix.isUnit_iff_isUnit_det C).mp hu
  have he : C⁻¹=1+(1-C)*C⁻¹ := by
    rw [sub_mul,one_mul,Matrix.mul_nonsing_inv C hd]
    noncomm_ring
  have hb : ‖C⁻¹‖ ≤ 1+rho*‖C⁻¹‖ := by
    calc
      _ = ‖1+(1-C)*C⁻¹‖ := congrArg norm he
      _ ≤ ‖(1:Mat4)‖+‖(1-C)*C⁻¹‖ := norm_add_le _ _
      _ ≤ 1+‖1-C‖*‖C⁻¹‖ := by rw [norm_one]; exact add_le_add le_rfl (norm_mul_le (1-C) C⁻¹)
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right hdef (norm_nonneg C⁻¹))
  apply (le_div_iff₀ (sub_pos.mpr hrho)).mpr
  nlinarith

theorem preconditioned_inverse_identity (P B : Mat4) {rho : ℝ}
    (hdef : ‖1-B*P‖ ≤ rho) (hrho : rho<1) :
    P⁻¹=(B*P)⁻¹*B := by
  have hp := isUnit_iff_ne_zero.mpr (preconditioner_determinant_ne_zero P B hdef hrho)
  have hu : IsUnit (B*P) := by
    simpa only [sub_sub_cancel] using
      (isUnit_one_sub_of_norm_lt_one (hdef.trans_lt hrho) : IsUnit (1-(1-B*P)))
  have hc := (Matrix.isUnit_iff_isUnit_det (B*P)).mp hu
  calc
    P⁻¹ = ((B*P)⁻¹*(B*P))*P⁻¹ := by rw [Matrix.nonsing_inv_mul _ hc,one_mul]
    _ = (B*P)⁻¹*B := by rw [mul_assoc,mul_assoc,Matrix.mul_nonsing_inv P hp,mul_one]

theorem preconditioned_residual_norm (P B R : Mat4) {rho : ℝ}
    (hdef : ‖1-B*P‖ ≤ rho) (hrho : rho<1) :
    ‖P⁻¹*R‖ ≤ ‖B*R‖/(1-rho) := by
  rw [preconditioned_inverse_identity P B hdef hrho,mul_assoc]
  calc
    _ ≤ ‖(B*P)⁻¹‖*‖B*R‖ := norm_mul_le _ _
    _ ≤ (1/(1-rho))*‖B*R‖ :=
      mul_le_mul_of_nonneg_right (preconditioned_inverse_norm (B*P) hdef hrho) (norm_nonneg _)
    _ = _ := by ring

theorem preconditioned_original_residual_enclosure (F P B K : ℝ → Mat4)
    (a b q eta rho delta : ℝ)
    (hF : ∀ t ∈ Icc a b,HasDerivAt F (K t*F t) t)
    (hP : ∀ t ∈ Icc a b,HasDerivAt P (deriv P t) t)
    (hdef : ∀ t ∈ Icc a b,‖1-B t*P t‖ ≤ rho)
    (hrho : rho<1)
    (hres : ∀ t ∈ Icc a b,‖B t*(deriv P t-K t*P t)‖ ≤ eta)
    (hq : eta/(1-rho) ≤ q)
    (hinit : ‖(P a)⁻¹*F a-1‖ ≤ delta) :
    ∀ t ∈ Icc a b,
      ‖(P t)⁻¹*F t-1‖ ≤ (1+delta)*Real.exp (q*(t-a))-1 ∧
      ‖F t-P t‖ ≤ ‖P t‖*((1+delta)*Real.exp (q*(t-a))-1) := by
  apply original_relative_residual_bound F P K (fun t => deriv P t-K t*P t) a b q delta hF
  · intro t ht
    simpa only [add_sub_cancel] using hP t ht
  · exact fun t ht => preconditioner_determinant_ne_zero (P t) (B t) (hdef t ht) hrho
  · intro t ht
    exact (preconditioned_residual_norm (P t) (B t) _ (hdef t ht) hrho).trans
      ((div_le_div_of_nonneg_right (hres t ht) (sub_pos.mpr hrho).le).trans hq)
  · exact hinit

end Mukanov

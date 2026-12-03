import Inflation.Modulation.GammaConnection
import Inflation.Modulation.AdjointReduction

/-! The leading Coulomb row and its normalized invariant.
Norm and determinant asymptotics determine the limiting invariant. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Modulation
open Features Filter Topology

def coulombRow (P Q phiPlus phiMinus : ℝ) : Row4 :=
  packRow (2*P*Real.cos phiPlus+2*Q*Real.cos phiMinus)
    (2*P*Real.sin phiPlus+2*Q*Real.sin phiMinus)
    (-2*P*Real.sin phiPlus+2*Q*Real.sin phiMinus)
    (2*P*Real.cos phiPlus-2*Q*Real.cos phiMinus)

/-- The leading squared row norm is independent of both phases. -/
theorem coulomb_row_mass (P Q phiPlus phiMinus : ℝ) :
    rowMass (coulombRow P Q phiPlus phiMinus)=8*(P^2+Q^2) := by
  calc
    _ = 8*(P^2*((Real.sin phiPlus)^2+(Real.cos phiPlus)^2)+
      Q^2*((Real.sin phiMinus)^2+(Real.cos phiMinus)^2)) := by
        rw [rowMass_coordinates]
        dsimp [coulombRow,packRow]
        ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq,Real.sin_sq_add_cos_sq]; ring

/-- The leading row determinant in curvature-entropy order. -/
theorem coulomb_row_det (P Q phiPlus phiMinus : ℝ) :
    rowDet (coulombRow P Q phiPlus phiMinus)=4*(P^2-Q^2) := by
  calc
    _ = 4*(P^2*((Real.sin phiPlus)^2+(Real.cos phiPlus)^2)-
      Q^2*((Real.sin phiMinus)^2+(Real.cos phiMinus)^2)) := by
        dsimp [rowDet,rowArea,systemRow,environmentRow,coulombRow,packRow]
        ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq,Real.sin_sq_add_cos_sq]; ring

theorem coulomb_row_nonzero (P Q phiPlus phiMinus : ℝ) (hP : 0<P) :
    coulombRow P Q phiPlus phiMinus ≠ 0 := by
  intro hz
  have h := coulomb_row_mass P Q phiPlus phiMinus
  rw [hz] at h
  norm_num [rowMass,rowTotal,rowSq,rowDot,systemRow,environmentRow] at h
  nlinarith [sq_pos_of_pos hP,sq_nonneg Q]

/-- The interference ratio equals the normalized row invariant. -/
theorem coulomb_row_invariant (P Q phiPlus phiMinus : ℝ) (hP : 0<P) (hQ : 0≤Q) :
    rowInvariant (coulombRow P Q phiPlus phiMinus)=2*P*Q/(P^2+Q^2) := by
  apply (sq_eq_sq₀ (rowInvariant_nonneg _) (by positivity)).mp
  rw [rowInvariant_gram _ (coulomb_row_nonzero _ _ _ _ hP),coulomb_row_mass,coulomb_row_det]
  have hD : P^2+Q^2 ≠ 0 := by positivity
  field_simp
  ring

/-- The Gamma connection coefficients give the hyperbolic-secant invariant for arbitrary phases. -/
theorem connection_row_invariant (c : ℂ) (r phiPlus phiMinus : ℝ) (hc : c ≠ 0) (hr : r ≠ 0) :
    rowInvariant (coulombRow ‖connectionPlus c r‖ ‖connectionMinus c r‖ phiPlus phiMinus)=
      sech (Real.pi*|r|/2) := by
  rw [coulomb_row_invariant _ _ _ _
    (norm_pos_iff.mpr (connection_coefficients_nonzero c r hc hr).2) (norm_nonneg _)]
  exact connection_mass_factor_cancels c r hc hr

/-- The real normalization a_*'(0) cancels separately from the endpoint factor. -/
theorem normalized_connection_row_invariant (c : ℂ) (r N phiPlus phiMinus : ℝ)
    (hc : c ≠ 0) (hr : r ≠ 0) (hN : N ≠ 0) :
    rowInvariant (N⁻¹ • coulombRow ‖connectionPlus c r‖ ‖connectionMinus c r‖ phiPlus phiMinus)=
      sech (Real.pi*|r|/2) := by
  rw [rowInvariant_scale _ (coulomb_row_nonzero _ _ _ _
    (norm_pos_iff.mpr (connection_coefficients_nonzero c r hc hr).2)) _ (inv_ne_zero hN)]
  exact connection_row_invariant c r phiPlus phiMinus hc hr

/-- The Gram limits imply the invariant limit even while individual row
coordinates retain their two oscillating phases. -/
theorem invariant_limit_of_gram (w : ℝ → Row4) (D d : ℝ) (hD : 0<D)
    (hm : Tendsto (fun x => rowMass (w x)) atTop (𝓝 D))
    (hd : Tendsto (fun x => rowDet (w x)) atTop (𝓝 d)) :
    Tendsto (fun x => rowInvariant (w x)) atTop (𝓝 (Real.sqrt (1-4*d^2/D^2))) := by
  have hq : Tendsto (fun x => 1-4*(rowDet (w x))^2/(rowMass (w x))^2)
      atTop (𝓝 (1-4*d^2/D^2)) :=
    tendsto_const_nhds.sub ((tendsto_const_nhds.mul (hd.pow 2)).div (hm.pow 2) (pow_ne_zero _ hD.ne'))
  have ht := Real.continuous_sqrt.continuousAt.tendsto.comp hq
  apply ht.congr'
  filter_upwards [hm.eventually (Ioi_mem_nhds hD)] with x hx
  have hw : w x ≠ 0 := by
    intro hz
    rw [hz] at hx
    norm_num [rowMass,rowTotal,rowSq,rowDot,systemRow,environmentRow] at hx
  change Real.sqrt (1-4*(rowDet (w x))^2/(rowMass (w x))^2)=rowInvariant (w x)
  rw [← rowInvariant_gram _ hw,Real.sqrt_sq_eq_abs,abs_of_nonneg (rowInvariant_nonneg _)]

/-- The common norm and determinant determine the ultraviolet amplitude. -/
theorem coulomb_gram_limit (w : ℝ → Row4) (P Q : ℝ) (hP : 0<P) (hQ : 0≤Q)
    (hm : Tendsto (fun x => rowMass (w x)) atTop (𝓝 (8*(P^2+Q^2))))
    (hd : Tendsto (fun x => rowDet (w x)) atTop (𝓝 (4*(P^2-Q^2)))) :
    Tendsto (fun x => rowInvariant (w x)) atTop (𝓝 (2*P*Q/(P^2+Q^2))) := by
  have he := rowInvariant_gram (coulombRow P Q 0 0) (coulomb_row_nonzero P Q 0 0 hP)
  rw [coulomb_row_invariant _ _ _ _ hP hQ,coulomb_row_mass,coulomb_row_det] at he
  have ht := invariant_limit_of_gram w (8*(P^2+Q^2)) (4*(P^2-Q^2)) (by positivity) hm hd
  rw [← he,Real.sqrt_sq_eq_abs,abs_of_nonneg (by positivity)] at ht
  exact ht

end Inflation.Modulation

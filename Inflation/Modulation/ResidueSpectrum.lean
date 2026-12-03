import Inflation.Modulation.LateResidue

/-! The exact characteristic polynomial of the physical late-time residue.
The zero root is simple and the repeated stable root is retained. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Modulation

def residueFour (r m : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0,-1,r,0; 0,3,0,0; 0,0,0,-1; 0,-r,physicalMassSq r m,3]

theorem residueFour_original_order (r m : ℝ) (i j : Phase) :
    lateResidue r m i j=residueFour r m (phaseIndex i) (phaseIndex j) := rfl

/-- The characteristic polynomial of the late-time residue matrix. -/
theorem residue_characteristic (r m : ℝ) (z : ℂ) :
    Matrix.det (z • (1 : Matrix (Fin 4) (Fin 4) ℂ)-(residueFour r m).map Complex.ofReal)=
      z*(z-3)*(z^2-3*z+(physicalMassSq r m : ℝ)) := by
  rw [Matrix.det_succ_column_zero]
  norm_num [residueFour,Matrix.det_fin_three,Fin.sum_univ_succ,Matrix.submatrix_apply,
    Matrix.one_apply,Fin.zero_succAbove,Fin.succ,Matrix.cons_val]
  ring

/-- The coefficient at the simple zero root is the derivative of the actual
characteristic determinant. -/
theorem residue_characteristic_derivative_zero (r m : ℝ) :
    HasDerivAt (fun z : ℂ => Matrix.det (z • (1 : Matrix (Fin 4) (Fin 4) ℂ)-
      (residueFour r m).map Complex.ofReal)) (-3*(physicalMassSq r m : ℝ)) 0 := by
  have he : (fun z : ℂ => Matrix.det (z • (1 : Matrix (Fin 4) (Fin 4) ℂ)-
      (residueFour r m).map Complex.ofReal))=
      (fun z : ℂ => z*(z-3)*(z^2-3*z+(physicalMassSq r m : ℝ))) :=
    funext (residue_characteristic r m)
  rw [he]
  have hz := hasDerivAt_id (0 : ℂ)
  have h1 := hz.mul (hz.sub_const 3)
  have h2 := ((hz.pow 2).sub (hz.const_mul 3)).add_const ((physicalMassSq r m : ℝ) : ℂ)
  convert! h1.mul h2 using 1 ; norm_num

/-- The threshold has a repeated stable eigenvalue and the same simple zero. -/
theorem repeated_residue_characteristic (r m : ℝ) (h : physicalMassSq r m=9/4) (z : ℂ) :
    Matrix.det (z • (1 : Matrix (Fin 4) (Fin 4) ℂ)-(residueFour r m).map Complex.ofReal)=
      z*(z-3)*(z-3/2)^2 := by
  rw [residue_characteristic,h]
  push_cast
  ring

end Inflation.Modulation

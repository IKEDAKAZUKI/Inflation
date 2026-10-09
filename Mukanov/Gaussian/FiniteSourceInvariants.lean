import Mukanov.Bosonic.SourceCovarianceGeometry
import Mukanov.Symplectic.StableFrequency
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! Exact invariants for the original n=1/5 finite-energy source. The response
and noise stay in the original input coordinates. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mukanov
open Bosonic

def sourcePhaseEquiv : (Fin 2 ⊕ Fin 2) ≃ Phase where
  toFun := Sum.elim (fun i => (0,i)) (fun i => (1,i))
  invFun := fun p => if p.1=0 then Sum.inl p.2 else Sum.inr p.2
  left_inv := by intro p; cases p <;> simp
  right_inv := by rintro ⟨s,i⟩; fin_cases s <;> simp

def fifthSourcePT (Phi : OneModeGaussianData) : Mat4 :=
  referencePTCovariance (tmsvOutputCovariance Phi (1/5))

theorem fifth_source_cross_square : (tmsvC (1/5))^2=(6/25:ℝ) := by
  have h := tmsvC_sq (n := 1/5) (by norm_num)
  norm_num [tmsvV] at h
  exact h

theorem fifth_source_pt_blocks (Phi : OneModeGaussianData) :
    fifthSourcePT Phi=
      fromBlocks ((7/10:ℝ) • (Phi.X*Phi.X.transpose)+Phi.Y)
        (tmsvC (1/5) • Phi.X) (tmsvC (1/5) • Phi.X.transpose) ((7/10:ℝ) • (1:Mat2)) := by
  ext ⟨s,i⟩ ⟨t,j⟩
  fin_cases s <;> fin_cases i <;> fin_cases t <;> fin_cases j <;>
    simp [fifthSourcePT,referencePTCovariance,referenceMomentumSign,tmsvOutputCovariance,
      tmsvCovariance,tmsvV,tmsvZ,Mat2.ofEntries,fromBlocks,
      Matrix.mul_apply,Matrix.transpose_apply,Mat2.transpose,Fintype.sum_prod_type,Fin.sum_univ_two] <;> ring

theorem phase_blocks_submatrix (A B C D : Mat2) :
    (fromBlocks A B C D).submatrix sourcePhaseEquiv sourcePhaseEquiv=Matrix.fromBlocks A B C D := by
  ext i j
  cases i <;> cases j <;> rfl

theorem fifth_source_pt_determinant (Phi : OneModeGaussianData) :
    Matrix.det (fifthSourcePT Phi)=
      (49/100:ℝ)*Matrix.det (Phi.Y+(5/14:ℝ) • (Phi.X*Phi.X.transpose)) := by
  let D : Mat2 := (7/10:ℝ) • (1:Mat2)
  have hleft : ((10/7:ℝ) • (1:Mat2))*D=1 := by dsimp [D]; simp [Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  letI : Invertible D := invertibleOfLeftInverse _ _ hleft
  have hi : D⁻¹=(10/7:ℝ) • (1:Mat2) := Matrix.inv_eq_left_inv hleft
  rw [fifth_source_pt_blocks,← Matrix.det_submatrix_equiv_self sourcePhaseEquiv,phase_blocks_submatrix]
  change Matrix.det (Matrix.fromBlocks _ _ _ D)=_
  rw [Matrix.det_fromBlocks₂₂,Matrix.invOf_eq_nonsing_inv,hi]
  have hD : Matrix.det D=(49/100:ℝ) := by norm_num [D,Matrix.det_fin_two]
  rw [hD]
  congr 1
  apply congrArg Matrix.det
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Matrix.transpose_apply,Mat2.transpose,Fin.sum_univ_two] <;>
    ring_nf <;> rw [fifth_source_cross_square] <;> ring

theorem fifth_source_pt_delta (Phi : OneModeGaussianData) :
    Sp4.symplecticDelta (fifthSourcePT Phi)=
      Matrix.det ((7/10:ℝ) • (Phi.X*Phi.X.transpose)+Phi.Y)+(49/100:ℝ)+
        (12/25:ℝ)*Matrix.det Phi.X := by
  have hs : Phi.Y 1 0=Phi.Y 0 1 := Phi.y_symm.apply 0 1
  rw [fifth_source_pt_blocks]
  simp [Sp4.symplecticDelta,Matrix.trace,Matrix.mul_apply,Matrix.transpose_apply,Mat2.transpose,
    Matrix.det_fin_two,fromBlocks,omega4,Mat2.omega,Fintype.sum_prod_type,Fin.sum_univ_two,hs]
  ring_nf
  rw [fifth_source_cross_square]
  ring

end Mukanov

import Inflation.Symplectic.SkewNormalForm
import Inflation.Gaussian.PositiveCanonicalization

/-! Constructive real two-mode Williamson decomposition from the same positive
matrix. Both frequencies are positive and may coincide. No diagonalizer is assumed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Matrix.Norms.L2Operator MatrixOrder
namespace Inflation.Sp4

@[simp] theorem paired_diagonal_transpose (nu mu : ℝ) :
    (pairedDiagonal nu mu).transpose=pairedDiagonal nu mu := by simp [pairedDiagonal]

@[simp] theorem paired_diagonal_mul (a b c d : ℝ) :
    pairedDiagonal a b*pairedDiagonal c d=pairedDiagonal (a*c) (b*d) := by
  simp only [pairedDiagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  by_cases hi : i.1=0 <;> simp [hi]

@[simp] theorem paired_diagonal_one : pairedDiagonal 1 1=(1 : Phase) := by simp [pairedDiagonal]

theorem paired_diagonal_commutes_omega (nu mu : ℝ) :
    pairedDiagonal nu mu*omega4=omega4*pairedDiagonal nu mu := by
  ext ⟨i,a⟩ ⟨j,b⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
    norm_num [pairedDiagonal,omega4,Mat2.omega,Matrix.mul_apply,
      Fintype.sum_prod_type,Fin.sum_univ_two]

theorem inverse_sqrt_sandwich (nu : ℝ) (hn : 0 < nu) :
    (Real.sqrt nu)⁻¹*nu*(Real.sqrt nu)⁻¹=1 := by
  have hs : Real.sqrt nu ≠ 0 := (Real.sqrt_pos.mpr hn).ne'
  have hsq : Real.sqrt nu*Real.sqrt nu=nu := Real.mul_self_sqrt hn.le
  calc
    _ = (Real.sqrt nu)⁻¹*(Real.sqrt nu*Real.sqrt nu)*(Real.sqrt nu)⁻¹ := by rw [hsq]
    _ = 1 := by field_simp

theorem inverse_paired_sqrt_sandwich (nu mu : ℝ) (hn : 0 < nu) (hm : 0 < mu) :
    pairedDiagonal (Real.sqrt nu)⁻¹ (Real.sqrt mu)⁻¹*pairedDiagonal nu mu*
      pairedDiagonal (Real.sqrt nu)⁻¹ (Real.sqrt mu)⁻¹=1 := by
  rw [paired_diagonal_mul,paired_diagonal_mul,inverse_sqrt_sandwich nu hn,
    inverse_sqrt_sandwich mu hm,paired_diagonal_one]

theorem original_omega_det_nonzero : Matrix.det omega4 ≠ 0 := by
  intro hz
  have h := congrArg Matrix.det omega_square
  rw [Matrix.det_mul,hz,zero_mul] at h
  norm_num [Matrix.det_neg] at h

theorem positive_matrix_sqrt_data (V : Phase) (hV : V.PosDef) :
    (CFC.sqrt V).transpose=CFC.sqrt V ∧ CFC.sqrt V*CFC.sqrt V=V ∧
      Matrix.det (CFC.sqrt V) ≠ 0 := by
  have hp : (CFC.sqrt V).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg V)
  refine ⟨Matrix.isHermitian_iff_isSymm.mp hp.isHermitian,
    CFC.sqrt_mul_sqrt_self V hV.posSemidef.nonneg,?_⟩
  intro hz
  have he := congrArg Matrix.det (CFC.sqrt_mul_sqrt_self V hV.posSemidef.nonneg)
  rw [Matrix.det_mul,hz,zero_mul] at he
  exact hV.det_pos.ne' he.symm

theorem positive_matrix_skew_data (V : Phase) (hV : V.PosDef) :
    (CFC.sqrt V*omega4*CFC.sqrt V).transpose = -(CFC.sqrt V*omega4*CFC.sqrt V) ∧
      Matrix.det (CFC.sqrt V*omega4*CFC.sqrt V) ≠ 0 := by
  obtain ⟨hs,_,hd⟩ := positive_matrix_sqrt_data V hV
  constructor
  · rw [Matrix.transpose_mul,Matrix.transpose_mul,hs,omega_transpose]
    noncomm_ring
  · simp only [Matrix.det_mul]
    exact mul_ne_zero (mul_ne_zero hd original_omega_det_nonzero) hd

/-- The reconstruction and symplecticity are proved for the very same S. -/
theorem williamson_from_oriented_skew (V : Phase) (hV : V.PosDef)
    (nu mu : ℝ) (hn : 0 < nu) (hm : 0 < mu) (O : Phase) (ho : O.transpose*O=1)
    (hdiag : O.transpose*(CFC.sqrt V*omega4*CFC.sqrt V)*O=pairedDiagonal nu mu*omega4) :
    let S := CFC.sqrt V*O*pairedDiagonal (Real.sqrt nu)⁻¹ (Real.sqrt mu)⁻¹
    S*omega4*S.transpose=omega4 ∧ S*pairedDiagonal nu mu*S.transpose=V := by
  let R := CFC.sqrt V
  let E := pairedDiagonal (Real.sqrt nu)⁻¹ (Real.sqrt mu)⁻¹
  let S := R*O*E
  obtain ⟨hR,hR2,_⟩ := positive_matrix_sqrt_data V hV
  have hE : E.transpose=E := paired_diagonal_transpose _ _
  have hEO : E*omega4=omega4*E := paired_diagonal_commutes_omega _ _
  have hED : E*pairedDiagonal nu mu*E=1 := inverse_paired_sqrt_sandwich nu mu hn hm
  have hOO : O*O.transpose=1 := mul_eq_one_comm.mp ho
  have hleft : S.transpose*omega4*S=omega4 := by
    dsimp [S]
    rw [Matrix.transpose_mul,Matrix.transpose_mul,hE,hR]
    calc
      _ = E*(O.transpose*(R*omega4*R)*O)*E := by noncomm_ring
      _ = E*(pairedDiagonal nu mu*omega4)*E := by rw [hdiag]
      _ = (E*pairedDiagonal nu mu*E)*omega4 := by
        calc
          _ = E*pairedDiagonal nu mu*(omega4*E) := by noncomm_ring
          _ = E*pairedDiagonal nu mu*(E*omega4) := by rw [← hEO]
          _ = _ := by noncomm_ring
      _ = omega4 := by rw [hED,one_mul]
  have hright : S*omega4*S.transpose=omega4 := by
    have hh := symplectic_transpose_law S.transpose (by
      change S.transpose*omega4*S.transpose.transpose=omega4
      simpa only [Matrix.transpose_transpose] using hleft)
    simpa only [Matrix.transpose_transpose] using hh
  refine ⟨hright,?_⟩
  change S*pairedDiagonal nu mu*S.transpose=V
  dsimp [S]
  rw [Matrix.transpose_mul,Matrix.transpose_mul,hE,hR]
  calc
    _ = R*O*(E*pairedDiagonal nu mu*E)*O.transpose*R := by noncomm_ring
    _ = R*R := by rw [hED,mul_one,mul_assoc R O O.transpose,hOO,mul_one]
    _ = V := hR2

/-- Every real positive-definite original four-quadrature covariance has a
Williamson decomposition, including equality of its symplectic frequencies. -/
theorem original_two_mode_williamson (V : Phase) (hV : V.PosDef) :
    ∃ (nu mu : ℝ) (S : Phase), 0 < nu ∧ 0 < mu ∧
      S*omega4*S.transpose=omega4 ∧ S*pairedDiagonal nu mu*S.transpose=V := by
  obtain ⟨hk,hd⟩ := positive_matrix_skew_data V hV
  obtain ⟨nu,mu,O,hn,hm,ho,hdiag⟩ := skew_normal_form _ hk hd
  exact ⟨nu,mu,_,hn,hm,williamson_from_oriented_skew V hV nu mu hn hm O ho hdiag⟩

end Inflation.Sp4

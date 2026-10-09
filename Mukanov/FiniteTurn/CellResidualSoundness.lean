import Mukanov.FiniteTurn.CellGeneratorSoundness
import Mukanov.Analysis.CellJoins

/-! Each accepted finite cell bounds the residual of the original matrix ODE. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mukanov
open Set
open scoped Matrix.Norms.L2Operator

def FiniteTurnCellData.approximation (c : FiniteTurnCellData) (N : ℝ) : Mat4 :=
  dyadicMatrixCell cellBits c.propagator (c.midpoint:ℝ) (c.radius:ℝ) N

def FiniteTurnCellData.preconditioner (c : FiniteTurnCellData) (N : ℝ) : Mat4 :=
  dyadicMatrixCell cellBits (integerSymplecticInverse c.propagator) (c.midpoint:ℝ) (c.radius:ℝ) N

theorem integer_symplectic_inverse_eval (P : IntegerMatrixPolynomial) (u : ℝ) :
    integerMatrixEval (integerSymplecticInverse P) u=
      -omega4*(integerMatrixEval P u).transpose*omega4 := by
  ext ⟨s,i⟩ ⟨t,j⟩
  fin_cases s <;> fin_cases i <;> fin_cases t <;> fin_cases j <;>
    simp [integerMatrixEval,integerSymplecticInverse,phaseFlip,phaseSign,
      integer_polynomial_scale,omega4,Mat2.omega,Matrix.mul_apply,Matrix.transpose_apply,
      Fintype.sum_prod_type,Fin.sum_univ_two]

theorem finite_cell_preconditioner_formula (c : FiniteTurnCellData) (N : ℝ) :
    c.preconditioner N=-omega4*(c.approximation N).transpose*omega4 := by
  unfold FiniteTurnCellData.preconditioner FiniteTurnCellData.approximation
    dyadicMatrixCell dyadicMatrixValue
  rw [integer_symplectic_inverse_eval]
  simp only [Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul]

theorem finite_cell_preconditioner_norm (c : FiniteTurnCellData) (N : ℝ) :
    ‖c.preconditioner N‖=‖c.approximation N‖ := by
  rw [finite_cell_preconditioner_formula]
  have h : -omega4*(c.approximation N).transpose*omega4=
      -(omega4*(c.approximation N).transpose*omega4) := by noncomm_ring
  rw [h,norm_neg,opNorm_omega4_sandwich,opNorm_transpose4]

theorem scaled_matrix_inverse_defect (D : ℝ) (hD : D ≠ 0) (P B : Mat4) :
    (1/D^2:ℝ) • (D^2 • (1:Mat4)-B*P)=
      1-((1/D:ℝ) • B)*((1/D:ℝ) • P) := by
  rw [smul_sub,smul_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  have h1 : (1/D^2)*D^2=1 := by field_simp
  have h2 : (1/D)*(1/D)=1/D^2 := by ring
  rw [h1,one_smul,h2]

theorem scaled_matrix_residual (D k : ℝ) (hD : D ≠ 0) (P K V : Mat4) :
    (1/D^2:ℝ) • ((D*k) • V-K*P)=
      k • ((1/D:ℝ) • V)-((1/D:ℝ) • K)*((1/D:ℝ) • P) := by
  rw [smul_sub,smul_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,smul_smul]
  have h1 : (1/D^2)*(D*k)=k*(1/D) := by field_simp <;> ring
  have h2 : (1/D)*(1/D)=1/D^2 := by ring
  rw [h1,h2]

theorem finite_cell_inverse_defect_identity (c : FiniteTurnCellData) (N : ℝ) :
    (1/(cellDenominator:ℝ)^2:ℝ) • integerMatrixEval (finiteCellInverseDefect c) (c.coordinate N)=
      1-c.preconditioner N*c.approximation N := by
  simp only [finiteCellInverseDefect,integer_matrix_sub_eval,integer_matrix_one_eval,integer_matrix_mul_eval]
  push_cast
  rw [scaled_matrix_inverse_defect _ cell_denominator_positive.ne']
  simp only [FiniteTurnCellData.preconditioner,FiniteTurnCellData.approximation,
    dyadicMatrixCell,dyadicMatrixValue,FiniteTurnCellData.coordinate,cell_denominator_cast]

theorem finite_cell_approximation_derivative (c : FiniteTurnCellData) (N : ℝ) :
    HasDerivAt c.approximation
      ((1/(c.radius:ℝ):ℝ) • dyadicMatrixValue cellBits (integerMatrixDeriv c.propagator) (c.coordinate N)) N :=
  dyadic_matrix_cell_derivative cellBits c.propagator _ _ N

theorem finite_cell_residual_polynomial_identity (c : FiniteTurnCellData) (N : ℝ) :
    (1/(cellDenominator:ℝ)^2:ℝ) • integerMatrixEval (finiteCellPolynomialResidual c) (c.coordinate N)=
      deriv c.approximation N-
        dyadicMatrixValue cellBits (finiteCellGeneratorPolynomial c) (c.coordinate N)*c.approximation N := by
  rw [(finite_cell_approximation_derivative c N).deriv]
  simp only [finiteCellPolynomialResidual,integer_matrix_sub_eval,integer_matrix_scale_eval,integer_matrix_mul_eval]
  push_cast
  rw [scaled_matrix_residual _ _ cell_denominator_positive.ne']
  have hr : (1/(c.radius:ℝ):ℝ)=(2:ℝ)^(c.widthExp+1) := by
    unfold FiniteTurnCellData.radius
    push_cast
    simp
  rw [hr]
  simp only [dyadicMatrixValue,FiniteTurnCellData.approximation,dyadicMatrixCell,
    FiniteTurnCellData.coordinate,cell_denominator_cast]

theorem finite_cell_polynomial_error_bound (c : FiniteTurnCellData) {N : ℝ}
    (hN : N ∈ Icc (c.left:ℝ) (c.right:ℝ)) :
    ‖deriv c.approximation N-
        dyadicMatrixValue cellBits (finiteCellGeneratorPolynomial c) (c.coordinate N)*c.approximation N‖ ≤
      (finiteCellPolynomialResidualBound c:ℝ) := by
  have hD := cell_denominator_positive
  rw [← finite_cell_residual_polynomial_identity,norm_smul,Real.norm_eq_abs,
    abs_of_pos (by positivity : 0<1/(cellDenominator:ℝ)^2)]
  unfold finiteCellPolynomialResidualBound
  push_cast
  have h := integer_matrix_spectral_bound (finiteCellPolynomialResidual c) (finite_cell_coordinate_bound c hN)
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by ring)

theorem finite_cell_P_bound (c : FiniteTurnCellData) {N : ℝ}
    (hN : N ∈ Icc (c.left:ℝ) (c.right:ℝ)) :
    ‖c.approximation N‖ ≤ (finiteCellPropagatorBound c:ℝ) := by
  have h := dyadic_matrix_bound cellBits c.propagator (finite_cell_coordinate_bound c hN)
  simpa only [FiniteTurnCellData.approximation,dyadicMatrixCell,FiniteTurnCellData.coordinate,
    finiteCellPropagatorBound,Rat.cast_div,Rat.cast_intCast,cell_denominator_cast] using h

theorem finite_cell_inverse_defect_bound (c : FiniteTurnCellData) (hc : c.Valid) {N : ℝ}
    (hN : N ∈ Icc (c.left:ℝ) (c.right:ℝ)) :
    ‖1-c.preconditioner N*c.approximation N‖ ≤ 1/16 := by
  have hD := cell_denominator_positive
  rcases hc with ⟨_,_,_,_,_,_,_,_,_,_,hdef,_⟩
  rw [← finite_cell_inverse_defect_identity,norm_smul,Real.norm_eq_abs,
    abs_of_pos (by positivity : 0<1/(cellDenominator:ℝ)^2)]
  have h := integer_matrix_spectral_bound (finiteCellInverseDefect c) (finite_cell_coordinate_bound c hN)
  have hn : (integerMatrixBound (finiteCellInverseDefect c):ℝ)/(cellDenominator:ℝ)^2 ≤ 1/16 := by
    have hcast : (((integerMatrixBound (finiteCellInverseDefect c):ℚ)/cellDenominator^2:ℚ):ℝ) ≤ ((1/16:ℚ):ℝ) := Rat.cast_le.mpr hdef
    simpa only [Rat.cast_div,Rat.cast_intCast,Rat.cast_pow,Rat.cast_one,Rat.cast_ofNat] using hcast
  calc
    _ ≤ (1/(cellDenominator:ℝ)^2)*(integerMatrixBound (finiteCellInverseDefect c):ℝ) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = (integerMatrixBound (finiteCellInverseDefect c):ℝ)/(cellDenominator:ℝ)^2 := by ring
    _ ≤ 1/16 := hn

theorem finite_cell_original_residual_bound (c : FiniteTurnCellData) (hc : c.Valid) {N : ℝ}
    (hN : N ∈ Icc (c.left:ℝ) (c.right:ℝ)) :
    ‖(c.approximation N)⁻¹*(deriv c.approximation N-
      Bosonic.finiteTurnNGenerator originalFiniteTurn N*c.approximation N)‖ ≤
        (cellResidualTolerance:ℝ) := by
  have hdef := finite_cell_inverse_defect_bound c hc hN
  have hp := finite_cell_P_bound c hN
  have hk := finite_cell_original_generator_enclosure c hc hN
  have hpoly := finite_cell_polynomial_error_bound c hN
  let R := deriv c.approximation N-Bosonic.finiteTurnNGenerator originalFiniteTurn N*c.approximation N
  have hr : ‖R‖ ≤ (finiteCellPolynomialResidualBound c:ℝ)+
      (finiteCellGeneratorError c:ℝ)*(finiteCellPropagatorBound c:ℝ) := by
    have hid : R=(deriv c.approximation N-
        dyadicMatrixValue cellBits (finiteCellGeneratorPolynomial c) (c.coordinate N)*c.approximation N)+
      (dyadicMatrixValue cellBits (finiteCellGeneratorPolynomial c) (c.coordinate N)-
        Bosonic.finiteTurnNGenerator originalFiniteTurn N)*c.approximation N := by dsimp [R]; noncomm_ring
    rw [hid]
    apply (norm_add_le _ _).trans
    apply add_le_add hpoly
    exact (norm_mul_le _ _).trans (mul_le_mul (by simpa only [norm_sub_rev] using hk) hp
      (norm_nonneg _) ((norm_nonneg _).trans hk))
  have h := preconditioned_residual_norm (c.approximation N) (c.preconditioner N) R hdef (by norm_num)
  have hb : ‖c.preconditioner N‖ ≤ (finiteCellPropagatorBound c:ℝ) := by
    simpa only [finite_cell_preconditioner_norm] using hp
  have hbr := (norm_mul_le (c.preconditioner N) R).trans
    (mul_le_mul hb hr (norm_nonneg _) ((norm_nonneg _).trans hb))
  have hn : (finiteCellTotalResidualBound c:ℝ) ≤ (cellResidualTolerance:ℝ) := by
    exact_mod_cast hc.2.2.2.2.2.2.2.2.2.2.2
  apply h.trans
  apply (div_le_div_of_nonneg_right hbr (by norm_num : (0:ℝ) ≤ 1-1/16)).trans
  simpa only [finiteCellTotalResidualBound,Rat.cast_div,Rat.cast_mul,
    Rat.cast_add,Rat.cast_sub,Rat.cast_one,Rat.cast_ofNat] using hn

theorem finite_cell_invertible (c : FiniteTurnCellData) (hc : c.Valid) {N : ℝ}
    (hN : N ∈ Icc (c.left:ℝ) (c.right:ℝ)) : Matrix.det (c.approximation N) ≠ 0 :=
  preconditioner_determinant_ne_zero _ _ (finite_cell_inverse_defect_bound c hc hN) (by norm_num)

end Mukanov

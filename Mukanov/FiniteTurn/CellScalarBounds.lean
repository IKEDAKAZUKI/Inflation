import Mukanov.FiniteTurn.RationalCellData
import Mukanov.FiniteTurn.ElementaryError

/-! Soundness of finite scalar certificates for the original turn and mass. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mukanov

@[simp] theorem cell_denominator_cast : (cellDenominator:ℝ)=(2:ℝ)^cellBits := by
  simp [cellDenominator]

theorem cell_denominator_positive : (0:ℝ)<(cellDenominator:ℝ) := by
  rw [cell_denominator_cast]
  positivity

def cellScalar (p : List ℤ) (u : ℝ) : ℝ := integerPolynomial p u/(cellDenominator:ℝ)

def cellScalarBound (p : List ℤ) : ℚ := (integerPolyBound p:ℚ)/cellDenominator

theorem cell_scalar_bound (p : List ℤ) {u : ℝ} (hu : |u| ≤ 1) :
    |cellScalar p u| ≤ (cellScalarBound p:ℝ) := by
  unfold cellScalar cellScalarBound
  push_cast
  rw [abs_div,abs_of_pos cell_denominator_positive]
  exact div_le_div_of_nonneg_right (integer_polynomial_bound p hu) cell_denominator_positive.le

theorem cell_exponential_sound (p : List ℤ) (a z : ℚ)
    (h : finiteCellExpValid p a z) {u : ℝ} (hu : |u| ≤ 1) :
    |Real.exp ((a:ℝ)+(z:ℝ)*u)-cellScalar p u| ≤ (cellExponentialTolerance:ℝ) := by
  simpa only [cellScalar,cell_denominator_cast] using
    rational_exponential_polynomial_enclosure cellBits 12 p a z cellExponentialTolerance
      h.1 h.2.1 h.2.2 hu

theorem cell_tanh_residual_identity (s : ℤ) (E T : List ℤ) (u : ℝ) :
    integerPolynomial (finiteCellTanhResidual s E T) u/(cellDenominator:ℝ)^2=
      (1+cellScalar E u)*cellScalar T u-(s:ℝ)*(1-cellScalar E u) := by
  simp only [finiteCellTanhResidual,integer_polynomial_add,integer_polynomial_mul,
    integer_polynomial_scale,integerPolynomial,Int.cast_neg,Int.cast_mul,zero_mul,add_zero]
  unfold cellScalar
  field_simp
  ring

theorem cell_tanh_error_sound (s : ℤ) (E T : List ℤ) (e : ℝ)
    (hs : |(s:ℝ)|=1) {u : ℝ} (hu : |u| ≤ 1)
    (he : |Real.exp e-cellScalar E u| ≤ (cellExponentialTolerance:ℝ)) :
    |(s:ℝ)*(1-Real.exp e)/(1+Real.exp e)-cellScalar T u| ≤
      (finiteCellTanhError s E T:ℝ) := by
  have hr : |(1+cellScalar E u)*cellScalar T u-(s:ℝ)*(1-cellScalar E u)| ≤
      (integerPolyBound (finiteCellTanhResidual s E T):ℝ)/(cellDenominator:ℝ)^2 := by
    rw [← cell_tanh_residual_identity,abs_div,abs_of_pos (sq_pos_of_pos cell_denominator_positive)]
    exact div_le_div_of_nonneg_right (integer_polynomial_bound _ hu) (sq_nonneg _)
  have h := quotient_tanh_error (s:ℝ) (Real.exp e) (cellScalar E u) (cellScalar T u)
    (cellExponentialTolerance:ℝ) _ hs (Real.exp_pos e).le he hr
  have hT := cell_scalar_bound T hu
  refine h.trans ?_
  unfold finiteCellTanhError cellScalarBound at *
  push_cast at *
  gcongr
  norm_num [cellExponentialTolerance]

theorem cell_turn_residual_identity (c : FiniteTurnCellData) (u : ℝ) :
    integerPolynomial (integerPolyAdd (integerPolyScale 5 c.turn)
      (integerPolyScale (-3) (integerPolyAdd c.tanhOn (integerPolyScale (-1) c.tanhOff)))) u/
      (5*(cellDenominator:ℝ))=
        cellScalar c.turn u-(3/5:ℝ)*(cellScalar c.tanhOn u-cellScalar c.tanhOff u) := by
  simp only [integer_polynomial_add,integer_polynomial_scale]
  norm_num only [Int.cast_ofNat,Int.cast_neg]
  unfold cellScalar
  ring

theorem cell_turn_error_sound (c : FiniteTurnCellData) (on off : ℝ)
    {u : ℝ} (hu : |u| ≤ 1)
    (hon : |on-cellScalar c.tanhOn u| ≤
      (finiteCellTanhError (finiteCellTanhSign c (-5/2)) c.expOn c.tanhOn:ℝ))
    (hoff : |off-cellScalar c.tanhOff u| ≤
      (finiteCellTanhError (finiteCellTanhSign c (3/2)) c.expOff c.tanhOff:ℝ)) :
    |(3/5:ℝ)*(on-off)-cellScalar c.turn u| ≤ (finiteCellTurnError c:ℝ) := by
  let res := integerPolyAdd (integerPolyScale 5 c.turn)
    (integerPolyScale (-3) (integerPolyAdd c.tanhOn (integerPolyScale (-1) c.tanhOff)))
  have hD := cell_denominator_positive
  have hd : |cellScalar c.turn u-(3/5:ℝ)*(cellScalar c.tanhOn u-cellScalar c.tanhOff u)| ≤
      (integerPolyBound res:ℝ)/(5*(cellDenominator:ℝ)) := by
    rw [← cell_turn_residual_identity,abs_div,abs_of_pos (mul_pos (by norm_num) cell_denominator_positive)]
    exact div_le_div_of_nonneg_right (integer_polynomial_bound res hu) (by positivity)
  have hid : (3/5:ℝ)*(on-off)-cellScalar c.turn u=
      (3/5:ℝ)*((on-cellScalar c.tanhOn u)-(off-cellScalar c.tanhOff u))+
      ((3/5:ℝ)*(cellScalar c.tanhOn u-cellScalar c.tanhOff u)-cellScalar c.turn u) := by ring
  rw [hid]
  have h0 := abs_sub (on-cellScalar c.tanhOn u) (off-cellScalar c.tanhOff u)
  have h1 := abs_add_le ((3/5:ℝ)*((on-cellScalar c.tanhOn u)-(off-cellScalar c.tanhOff u)))
    ((3/5:ℝ)*(cellScalar c.tanhOn u-cellScalar c.tanhOff u)-cellScalar c.turn u)
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3/5),abs_sub_comm ((3/5:ℝ)*_)] at h1
  unfold finiteCellTurnError
  push_cast
  dsimp [res] at hd
  linarith

theorem cell_heavy_residual_identity (c : FiniteTurnCellData) (u : ℝ) :
    integerPolynomial (finiteCellHeavyResidual c) u/(4*(cellDenominator:ℝ)^3)=
      cellScalar c.heavy u+cellScalar c.alpha u+
        (1/4+(cellScalar c.turn u)^2)*cellScalar c.beta u := by
  simp only [finiteCellHeavyResidual,integer_polynomial_add,integer_polynomial_scale,
    integer_polynomial_mul,integerPolynomial]
  push_cast
  unfold cellScalar
  field_simp
  ring

theorem cell_heavy_residual_bound (c : FiniteTurnCellData) {u : ℝ} (hu : |u| ≤ 1) :
    |cellScalar c.heavy u+cellScalar c.alpha u+(1/4+(cellScalar c.turn u)^2)*cellScalar c.beta u| ≤
      (integerPolyBound (finiteCellHeavyResidual c):ℝ)/(4*(cellDenominator:ℝ)^3) := by
  have hD := cell_denominator_positive
  rw [← cell_heavy_residual_identity,abs_div,abs_of_pos (by positivity : 0<4*(cellDenominator:ℝ)^3)]
  exact div_le_div_of_nonneg_right (integer_polynomial_bound _ hu) (by positivity)

end Mukanov

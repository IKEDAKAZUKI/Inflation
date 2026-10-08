import Mukanov.Analysis.PolynomialMatrix
import Mukanov.Bosonic.OriginalFiniteTurnBenchmarks

/-! The same original reference, retained marginal and physical observation
interval. Polynomial coefficient uncertainty includes the proved ODE error. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mukanov
open Set
open scoped Matrix.Norms.L2Operator

theorem original_cells_length : originalCells.length=618 := by decide +kernel

def originalCellAt (i : Fin 618) : FiniteTurnCellData :=
  originalCells[i.val]'(by rw [original_cells_length]; exact i.isLt)

theorem original_cell_at_member (i : Fin 618) : originalCellAt i ∈ originalCells :=
  List.getElem_mem _

def observationErrorCheck (c : FiniteTurnCellData) : Prop :=
  finiteCellPropagatorBound c*(4*cellResidualTolerance*(c.right+6)) ≤ originalPointError

instance (c : FiniteTurnCellData) : Decidable (observationErrorCheck c) :=
  inferInstanceAs (Decidable (finiteCellPropagatorBound c*(4*cellResidualTolerance*(c.right+6)) ≤ originalPointError))

def observationPolynomial (c : FiniteTurnCellData) : PolynomialMatrix.PMatrix :=
  fun i j => IntervalPolynomial.withError (c.propagator i j) originalPointError

namespace Bosonic

def finiteTurnObservationInterval : Set ℝ := Icc (finiteN originalFiniteTurn.epsilon 20) 6

theorem observation_interval_lower_bound {N : ℝ} (hN : N ∈ finiteTurnObservationInterval) : -3<N := by
  have ht := (original_preparation_time_enclosure 20 (by norm_num) _ original_replacement_time_checked).1
  have hc : (-3:ℚ)<originalReplacementTimeInterval.lo := by decide +kernel
  have hc' : (-3:ℝ)<(originalReplacementTimeInterval.lo:ℝ) := by exact_mod_cast hc
  exact (hc'.trans_le ht).trans_le hN.1

theorem observation_polynomial_contains (i : Fin 618) (he : observationErrorCheck (originalCellAt i))
    {N : ℝ} (hN : N ∈ Icc ((originalCellAt i).left:ℝ) ((originalCellAt i).right:ℝ)) :
    PolynomialMatrix.ContainsAt (observationPolynomial (originalCellAt i))
      ((originalCellAt i).coordinate N) (finiteTurnCertificateFrame originalFiniteTurn N) := by
  let c := originalCellAt i
  have herr := (original_cells_uniform_error c (original_cell_at_member i) N hN).2
  have hb : (finiteCellPropagatorBound c:ℝ)*cellTimeBudget (c.right:ℝ) ≤ (originalPointError:ℝ) := by
    unfold cellTimeBudget
    exact_mod_cast he
  intro j k
  apply IntervalPolynomial.error_contains
  have h := matrix_entry_error_bound _ _ (herr.trans hb) j k
  simpa only [FiniteTurnCellData.approximation,dyadicMatrixCell,dyadicMatrixValue,
    Matrix.smul_apply,smul_eq_mul,cellBits,FiniteTurnCellData.coordinate,one_div,div_eq_mul_inv,mul_comm,one_mul,integerMatrixEval,c] using h

def referencePolynomial (c : FiniteTurnCellData) : PolynomialMatrix.PMatrix :=
  PolynomialMatrix.right (observationPolynomial c) initialFrameInterval.symplecticInverse

def responsePolynomial (c : FiniteTurnCellData) : PolynomialMatrix.PMatrix :=
  PolynomialMatrix.right (observationPolynomial c) replacementFrameInterval.symplecticInverse

def correlationPolynomial (c : FiniteTurnCellData) : IntervalPolynomial.Poly :=
  PolynomialMatrix.correlation (referencePolynomial c)

def signedResponsePolynomial (c : FiniteTurnCellData) : IntervalPolynomial.Poly :=
  PolynomialMatrix.response (responsePolynomial c)

theorem original_reference_polynomial_contains (i : Fin 618) (he : observationErrorCheck (originalCellAt i))
    {N : ℝ} (hN : N ∈ Icc ((originalCellAt i).left:ℝ) ((originalCellAt i).right:ℝ)) :
    PolynomialMatrix.ContainsAt (referencePolynomial (originalCellAt i))
      ((originalCellAt i).coordinate N) (finiteTurnNFundamental originalFiniteTurn N) := by
  have h := PolynomialMatrix.right_contains (observation_polynomial_contains i he hN)
    (MatrixInterval.symplecticInverse_sound original_initial_frame_enclosure
      (finite_turn_certificate_frame_symplectic _ _))
  rw [finite_turn_certificate_frame_original_reference] at h
  exact h

theorem original_response_polynomial_contains (i : Fin 618) (he : observationErrorCheck (originalCellAt i))
    {N : ℝ} (hN : N ∈ Icc ((originalCellAt i).left:ℝ) ((originalCellAt i).right:ℝ)) :
    PolynomialMatrix.ContainsAt (responsePolynomial (originalCellAt i))
      ((originalCellAt i).coordinate N) (finiteTurnFlow originalFiniteTurn (finiteTurnAtEfold originalFiniteTurn N)) := by
  have h := PolynomialMatrix.right_contains (observation_polynomial_contains i he hN)
    (MatrixInterval.symplecticInverse_sound original_replacement_frame_enclosure
      (finite_turn_certificate_frame_symplectic _ _))
  rw [finite_turn_certificate_frame_original_replacement] at h
  exact h

def correlationRange (c : FiniteTurnCellData) (T : DyadicInterval) : DyadicInterval :=
  IntervalPolynomial.eval (correlationPolynomial c) (c.coordinateInterval T)

def responseRange (c : FiniteTurnCellData) (T : DyadicInterval) : DyadicInterval :=
  IntervalPolynomial.eval (signedResponsePolynomial c) (c.coordinateInterval T)

theorem correlation_range_sound (i : Fin 618) (he : observationErrorCheck (originalCellAt i))
    (T : DyadicInterval) (hw : (originalCellAt i).left ≤ T.lo ∧ T.hi ≤ (originalCellAt i).right)
    {N : ℝ} (hN : T.Contains N) : (correlationRange (originalCellAt i) T).Contains (finiteTurnXi originalFiniteTurn N) :=
  IntervalPolynomial.eval_sound _ (finite_cell_coordinate_interval _ hN)
    (PolynomialMatrix.correlation_contains (original_reference_polynomial_contains i he (finite_cell_interval_membership _ hw hN)))

theorem response_range_sound (i : Fin 618) (he : observationErrorCheck (originalCellAt i))
    (T : DyadicInterval) (hw : (originalCellAt i).left ≤ T.lo ∧ T.hi ≤ (originalCellAt i).right)
    {N : ℝ} (hN : T.Contains N) : (responseRange (originalCellAt i) T).Contains (finiteTurnResponseDet originalFiniteTurn N) :=
  IntervalPolynomial.eval_sound _ (finite_cell_coordinate_interval _ hN)
    (PolynomialMatrix.response_contains (original_response_polynomial_contains i he (finite_cell_interval_membership _ hw hN)))

end Bosonic
end Mukanov

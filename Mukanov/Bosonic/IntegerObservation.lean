import Mukanov.Analysis.IntegerPolynomialMatrix
import Mukanov.Bosonic.ObservationLiteralConstants
import Mukanov.Bosonic.ObservationSignChart

/-! Integer certificates for the same original observation interval.
Every original ODE enclosure and preparation surface is retained. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mukanov.Bosonic.IntegerObservation
open Set

abbrev initialInverse : IntegerPolynomialMatrix.IMatrix :=
  fun i j => IntegerInterval.ofDyadic (initialInverseLiteral i j)
abbrev replacementInverse : IntegerPolynomialMatrix.IMatrix :=
  fun i j => IntegerInterval.ofDyadic (replacementInverseLiteral i j)

def polynomial (c : FiniteTurnCellData) : IntegerPolynomialMatrix.PMatrix :=
  fun i j => IntegerIntervalPolynomial.withError (c.propagator i j) originalPointError

theorem polynomial_contains (i : Fin 618) (he : observationErrorCheck (originalCellAt i))
    {N : ℝ} (hN : N ∈ Icc ((originalCellAt i).left:ℝ) ((originalCellAt i).right:ℝ)) :
    IntegerPolynomialMatrix.ContainsAt (polynomial (originalCellAt i))
      ((originalCellAt i).coordinate N) (finiteTurnCertificateFrame originalFiniteTurn N) := by
  let c := originalCellAt i
  have herr := (original_cells_uniform_error c (original_cell_at_member i) N hN).2
  have hb : (finiteCellPropagatorBound c:ℝ)*cellTimeBudget (c.right:ℝ) ≤ (originalPointError:ℝ) := by
    unfold cellTimeBudget
    exact_mod_cast he
  intro j k
  apply IntegerIntervalPolynomial.error_contains
  have h := matrix_entry_error_bound _ _ (herr.trans hb) j k
  simpa only [FiniteTurnCellData.approximation,dyadicMatrixCell,dyadicMatrixValue,
    Matrix.smul_apply,smul_eq_mul,cellBits,FiniteTurnCellData.coordinate,one_div,div_eq_mul_inv,mul_comm,one_mul,integerMatrixEval,c] using h

theorem initial_inverse_sound : IntegerPolynomialMatrix.MatrixContains initialInverse
    ((finiteTurnCertificateFrame originalFiniteTurn (finiteN originalFiniteTurn.epsilon 250))⁻¹) := by
  have h := MatrixInterval.symplecticInverse_sound original_initial_frame_enclosure
    (finite_turn_certificate_frame_symplectic _ _)
  rw [← initialInverseLiteral_eq_original] at h
  exact fun i j => IntegerInterval.of_dyadic_sound (h i j)

theorem replacement_inverse_sound : IntegerPolynomialMatrix.MatrixContains replacementInverse
    ((finiteTurnCertificateFrame originalFiniteTurn (finiteN originalFiniteTurn.epsilon 20))⁻¹) := by
  have h := MatrixInterval.symplecticInverse_sound original_replacement_frame_enclosure
    (finite_turn_certificate_frame_symplectic _ _)
  rw [← replacementInverseLiteral_eq_original] at h
  exact fun i j => IntegerInterval.of_dyadic_sound (h i j)

def referencePolynomial (c : FiniteTurnCellData) : IntegerPolynomialMatrix.PMatrix :=
  IntegerPolynomialMatrix.right (polynomial c) initialInverse

def responsePolynomial (c : FiniteTurnCellData) : IntegerPolynomialMatrix.PMatrix :=
  IntegerPolynomialMatrix.right (polynomial c) replacementInverse

def correlationPolynomial (c : FiniteTurnCellData) : IntegerIntervalPolynomial.Poly :=
  IntegerPolynomialMatrix.correlation (referencePolynomial c)

def signedResponsePolynomial (c : FiniteTurnCellData) : IntegerIntervalPolynomial.Poly :=
  IntegerPolynomialMatrix.response (responsePolynomial c)

theorem reference_contains (i : Fin 618) (he : observationErrorCheck (originalCellAt i))
    {N : ℝ} (hN : N ∈ Icc ((originalCellAt i).left:ℝ) ((originalCellAt i).right:ℝ)) :
    IntegerPolynomialMatrix.ContainsAt (referencePolynomial (originalCellAt i))
      ((originalCellAt i).coordinate N) (finiteTurnNFundamental originalFiniteTurn N) := by
  have h := IntegerPolynomialMatrix.right_contains (polynomial_contains i he hN) initial_inverse_sound
  rw [finite_turn_certificate_frame_original_reference] at h
  exact h

theorem response_contains (i : Fin 618) (he : observationErrorCheck (originalCellAt i))
    {N : ℝ} (hN : N ∈ Icc ((originalCellAt i).left:ℝ) ((originalCellAt i).right:ℝ)) :
    IntegerPolynomialMatrix.ContainsAt (responsePolynomial (originalCellAt i))
      ((originalCellAt i).coordinate N) (finiteTurnFlow originalFiniteTurn (finiteTurnAtEfold originalFiniteTurn N)) := by
  have h := IntegerPolynomialMatrix.right_contains (polynomial_contains i he hN) replacement_inverse_sound
  rw [finite_turn_certificate_frame_original_replacement] at h
  exact h

def correlationRange (c : FiniteTurnCellData) (T : DyadicInterval) : IntegerInterval.Interval :=
  IntegerIntervalPolynomial.eval (correlationPolynomial c) (IntegerInterval.ofDyadic (c.coordinateInterval T))

def responseRange (c : FiniteTurnCellData) (T : DyadicInterval) : IntegerInterval.Interval :=
  IntegerIntervalPolynomial.eval (signedResponsePolynomial c) (IntegerInterval.ofDyadic (c.coordinateInterval T))

theorem correlation_range_sound (i : Fin 618) (he : observationErrorCheck (originalCellAt i))
    (T : DyadicInterval) (hw : (originalCellAt i).left ≤ T.lo ∧ T.hi ≤ (originalCellAt i).right)
    {N : ℝ} (hN : T.Contains N) :
    (correlationRange (originalCellAt i) T).Contains (finiteTurnXi originalFiniteTurn N) :=
  IntegerIntervalPolynomial.eval_sound _ (IntegerInterval.of_dyadic_sound (finite_cell_coordinate_interval _ hN))
    (IntegerPolynomialMatrix.correlation_contains (reference_contains i he (finite_cell_interval_membership _ hw hN)))

theorem response_range_sound (i : Fin 618) (he : observationErrorCheck (originalCellAt i))
    (T : DyadicInterval) (hw : (originalCellAt i).left ≤ T.lo ∧ T.hi ≤ (originalCellAt i).right)
    {N : ℝ} (hN : T.Contains N) :
    (responseRange (originalCellAt i) T).Contains (finiteTurnResponseDet originalFiniteTurn N) :=
  IntegerIntervalPolynomial.eval_sound _ (IntegerInterval.of_dyadic_sound (finite_cell_coordinate_interval _ hN))
    (IntegerPolynomialMatrix.response_contains (response_contains i he (finite_cell_interval_membership _ hw hN)))

end Mukanov.Bosonic.IntegerObservation

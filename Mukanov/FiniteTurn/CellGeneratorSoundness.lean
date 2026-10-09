import Mukanov.FiniteTurn.CellScalarBounds
import Mukanov.Bosonic.FiniteTurnRationalFrame

/-! Finite certificate inequalities bound the actual original e-fold generator. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mukanov
open Set
open scoped Matrix.Norms.L2Operator

def scalarCellGenerator (alpha r heavy : ℝ) : Mat4 :=
  blockMat4 (Mat2.ofEntries 1 alpha (-alpha) (-1))
    (Mat2.ofEntries (-r) 0 0 0) (Mat2.ofEntries 0 0 0 r)
    (Mat2.ofEntries 1 alpha heavy (-1))

theorem scalar_cell_generator_error (alpha r heavy A R H : ℝ) :
    ‖scalarCellGenerator alpha r heavy-scalarCellGenerator A R H‖ ≤
      3* |alpha-A|+2* |r-R|+|heavy-H| := by
  apply (matrix_spectral_le_entry_sum _).trans
  simp only [Fintype.sum_prod_type,Fin.sum_univ_two]
  change
    (((|(1:ℝ)-1|+|alpha-A|)+(|-r-(-R)|+|(0:ℝ)-0|))+
      ((|-alpha-(-A)|+|(-1:ℝ)-(-1)|)+(|(0:ℝ)-0|+|(0:ℝ)-0|)))+
    (((|(0:ℝ)-0|+|(0:ℝ)-0|)+(|(1:ℝ)-1|+|alpha-A|))+
      ((|(0:ℝ)-0|+|r-R|)+(|heavy-H|+|(-1:ℝ)-(-1)|))) ≤ _
  simp only [sub_self,abs_zero,zero_add,add_zero,neg_sub_neg,abs_sub_comm A alpha,abs_sub_comm R r]
  exact le_of_eq (by ring)

theorem finite_cell_generator_eval (c : FiniteTurnCellData) (u : ℝ) :
    dyadicMatrixValue cellBits (finiteCellGeneratorPolynomial c) u=
      scalarCellGenerator (cellScalar c.alpha u) (cellScalar c.turn u) (cellScalar c.heavy u) := by
  ext ⟨s,i⟩ ⟨t,j⟩
  fin_cases s <;> fin_cases i <;> fin_cases t <;> fin_cases j <;>
    simp [dyadicMatrixValue,integerMatrixEval,finiteCellGeneratorPolynomial,scalarCellGenerator,
      cellScalar,integerPolynomial,integer_polynomial_scale,blockMat4,Mat2.ofEntries,
      cellDenominator,div_eq_mul_inv,mul_comm]

def FiniteTurnCellData.coordinate (c : FiniteTurnCellData) (N : ℝ) : ℝ :=
  (N-(c.midpoint:ℝ))/(c.radius:ℝ)

theorem finite_cell_radius_positive (c : FiniteTurnCellData) : (0:ℝ)<(c.radius:ℝ) := by
  unfold FiniteTurnCellData.radius
  push_cast
  positivity

theorem finite_cell_coordinate_affine (c : FiniteTurnCellData) (N : ℝ) :
    (c.midpoint:ℝ)+(c.radius:ℝ)*c.coordinate N=N := by
  unfold FiniteTurnCellData.coordinate
  field_simp [(finite_cell_radius_positive c).ne']
  ring

theorem finite_cell_coordinate_bound (c : FiniteTurnCellData) {N : ℝ}
    (hN : N ∈ Icc (c.left:ℝ) (c.right:ℝ)) : |c.coordinate N| ≤ 1 := by
  apply centered_cell_coordinate_bound (finite_cell_radius_positive c)
  have hleft : (c.midpoint:ℝ)-(c.radius:ℝ)=(c.left:ℝ) := by
    unfold FiniteTurnCellData.midpoint
    push_cast
    ring
  have hright : (c.midpoint:ℝ)+(c.radius:ℝ)=(c.right:ℝ) := by
    unfold FiniteTurnCellData.midpoint FiniteTurnCellData.right
    push_cast
    ring
  simpa only [hleft,hright] using hN

theorem finite_cell_exp_affine (c : FiniteTurnCellData) (k center : ℚ) (N : ℝ) :
    ((k*(c.midpoint-center):ℚ):ℝ)+((k*c.radius:ℚ):ℝ)*c.coordinate N=
      (k:ℝ)*(N-(center:ℝ)) := by
  push_cast
  calc
    _ = (k:ℝ)*((c.midpoint:ℝ)+(c.radius:ℝ)*c.coordinate N-(center:ℝ)) := by ring
    _ = _ := by rw [finite_cell_coordinate_affine]

theorem finite_cell_tanh_identity (c : FiniteTurnCellData) (center : ℚ) (N : ℝ) :
    Real.tanh ((N-(center:ℝ))/(3/10))=
      (finiteCellTanhSign c center:ℝ)*
        (1-Real.exp ((finiteCellExpSlope c center:ℝ)*(N-(center:ℝ))))/
        (1+Real.exp ((finiteCellExpSlope c center:ℝ)*(N-(center:ℝ)))) := by
  by_cases h : center ≤ c.midpoint
  · simp only [finiteCellTanhSign,finiteCellExpSlope,h,if_true,Int.cast_one,one_mul]
    rw [tanh_exponential_positive_form]
    congr 2 <;> push_cast <;> ring
  · simp only [finiteCellTanhSign,finiteCellExpSlope,h,if_false,Int.cast_neg,Int.cast_one,neg_one_mul]
    rw [tanh_exponential_negative_form]
    congr 2 <;> push_cast <;> ring

theorem finite_cell_tanh_enclosure (c : FiniteTurnCellData) (center : ℚ) (E T : List ℤ)
    (hE : finiteCellExpValid E
      (finiteCellExpSlope c center*(c.midpoint-center)) (finiteCellExpSlope c center*c.radius))
    {N : ℝ} (hN : N ∈ Icc (c.left:ℝ) (c.right:ℝ)) :
    |Real.tanh ((N-(center:ℝ))/(3/10))-cellScalar T (c.coordinate N)| ≤
      (finiteCellTanhError (finiteCellTanhSign c center) E T:ℝ) := by
  have hu := finite_cell_coordinate_bound c hN
  have he := cell_exponential_sound E _ _ hE hu
  rw [finite_cell_exp_affine] at he
  rw [finite_cell_tanh_identity]
  exact cell_tanh_error_sound _ E T _
    (by unfold finiteCellTanhSign; split <;> norm_num) hu he

theorem finite_cell_original_scalar_enclosures (c : FiniteTurnCellData) (hc : c.Valid)
    {N : ℝ} (hN : N ∈ Icc (c.left:ℝ) (c.right:ℝ)) :
    |Real.exp (-(9999/10000:ℝ)*N)-cellScalar c.alpha (c.coordinate N)| ≤ (cellExponentialTolerance:ℝ) ∧
    |Real.exp ((9999/10000:ℝ)*N)-cellScalar c.beta (c.coordinate N)| ≤ (cellExponentialTolerance:ℝ) ∧
    |finiteTurnProfile (6/5) (-5/2) (3/2) (3/10) N-cellScalar c.turn (c.coordinate N)| ≤
      (finiteCellTurnError c:ℝ) := by
  rcases hc with ⟨_,_,_,_,hea,heb,heo,hef,_,_,_,_⟩
  have hu := finite_cell_coordinate_bound c hN
  have ha := cell_exponential_sound c.alpha _ _ hea hu
  have hb := cell_exponential_sound c.beta _ _ heb hu
  have hae : ((-(9999/10000)*c.midpoint:ℚ):ℝ)+((-(9999/10000)*c.radius:ℚ):ℝ)*c.coordinate N=
      -(9999/10000:ℝ)*N := by
    simpa only [sub_zero,Rat.cast_zero,Rat.cast_neg,Rat.cast_div,Rat.cast_ofNat] using
      finite_cell_exp_affine c (-(9999/10000)) 0 N
  have hbe : (((9999/10000)*c.midpoint:ℚ):ℝ)+(((9999/10000)*c.radius:ℚ):ℝ)*c.coordinate N=
      (9999/10000:ℝ)*N := by
    simpa only [sub_zero,Rat.cast_zero,Rat.cast_div,Rat.cast_ofNat] using
      finite_cell_exp_affine c (9999/10000) 0 N
  rw [hae] at ha
  rw [hbe] at hb
  refine ⟨ha,hb,?_⟩
  have hon := finite_cell_tanh_enclosure c (-5/2) c.expOn c.tanhOn (by simpa only [neg_div,sub_neg_eq_add] using heo) hN
  have hoff := finite_cell_tanh_enclosure c (3/2) c.expOff c.tanhOff hef hN
  have h := cell_turn_error_sound c _ _ hu hon hoff
  norm_num only [Rat.cast_div,Rat.cast_neg,Rat.cast_ofNat] at h
  simpa only [finiteTurnProfile,show (6/5:ℝ)/2=3/5 by norm_num,neg_div] using h

theorem finite_cell_original_generator_enclosure (c : FiniteTurnCellData) (hc : c.Valid)
    {N : ℝ} (hN : N ∈ Icc (c.left:ℝ) (c.right:ℝ)) :
    ‖Bosonic.finiteTurnNGenerator originalFiniteTurn N-
      dyadicMatrixValue cellBits (finiteCellGeneratorPolynomial c) (c.coordinate N)‖ ≤
        (finiteCellGeneratorError c:ℝ) := by
  rcases finite_cell_original_scalar_enclosures c hc hN with ⟨ha,hb,hr⟩
  have hu := finite_cell_coordinate_bound c hN
  rcases hc with ⟨_,_,_,_,_,_,_,_,hR,hB,_,_⟩
  have hr0 : |finiteTurnProfile (6/5) (-5/2) (3/2) (3/10) N| ≤ 6/5 :=
    finite_turn_profile_abs_le (by norm_num) _ _ _ N
  have hR' : |cellScalar c.turn (c.coordinate N)| ≤ 2 :=
    (cell_scalar_bound _ hu).trans (by unfold cellScalarBound; exact_mod_cast hR)
  have hbeta : |Real.exp ((9999/10000:ℝ)*N)| ≤ 500 := by
    have h := abs_sub (Real.exp ((9999/10000:ℝ)*N)) (cellScalar c.beta (c.coordinate N))
    have he : |Real.exp ((9999/10000:ℝ)*N)| ≤
        |Real.exp ((9999/10000:ℝ)*N)-cellScalar c.beta (c.coordinate N)|+|cellScalar c.beta (c.coordinate N)| :=
      by
        calc
          _ = |(Real.exp ((9999/10000:ℝ)*N)-cellScalar c.beta (c.coordinate N))+cellScalar c.beta (c.coordinate N)| := by rw [sub_add_cancel]
          _ ≤ _ := abs_add_le _ _
    have hp := cell_scalar_bound c.beta hu
    have hB' : (cellScalarBound c.beta:ℝ)+(cellExponentialTolerance:ℝ) ≤ 500 := by unfold cellScalarBound; exact_mod_cast hB
    linarith
  have hh := original_mass_entry_error _ _ _ _ _ _ _ _ _ _ _ ha hb hr hR' hr0 hbeta
    (cell_heavy_residual_bound c hu)
  rw [Bosonic.original_finite_turn_generator_exponential,finite_cell_generator_eval]
  change ‖scalarCellGenerator _ _ _-scalarCellGenerator _ _ _‖ ≤ _
  apply (scalar_cell_generator_error _ _ _ _ _ _).trans
  unfold finiteCellGeneratorError
  push_cast
  linarith

end Mukanov

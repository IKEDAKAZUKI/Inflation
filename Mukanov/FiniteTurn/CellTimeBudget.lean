import Mukanov.FiniteTurn.CellResidualSoundness
import Mukanov.FiniteTurn.CellChainData

/-! A rational error allowance composes the accepted original-model cells. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mukanov
open Set
open scoped Matrix.Norms.L2Operator

def cellTimeBudget (t : ℝ) : ℝ := 4*(cellResidualTolerance:ℝ)*(t+6)

theorem cell_time_budget_bounds {t : ℝ} (ht : t ∈ Icc (-6) 6) :
    0 ≤ cellTimeBudget t ∧ cellTimeBudget t ≤ 48/10^17 ∧ cellTimeBudget t ≤ 1 := by
  unfold cellTimeBudget cellResidualTolerance
  norm_num only [Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_ofNat]
  constructor
  · nlinarith [ht.1]
  · constructor <;> nlinarith [ht.2]

theorem exp_small_linear_bound {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x ≤ 1+2*x := by
  have h := Real.exp_bound (show |x| ≤ 1 from by rwa [abs_of_nonneg hx0]) (by norm_num : 0<(1:ℕ))
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,pow_zero,pow_one,
    Nat.factorial_one,Nat.factorial_zero,Nat.cast_one,div_one,zero_add,abs_of_nonneg hx0] at h
  linarith [(abs_le.mp h).2]

theorem cell_time_budget_step {a t b : ℝ}
    (ha : -6 ≤ a) (hat : a ≤ t) (htb : t ≤ b) (hb : b ≤ 6) :
    (1+cellTimeBudget a)*Real.exp ((cellResidualTolerance:ℝ)*(t-a))-1 ≤ cellTimeBudget b := by
  have hq : (0:ℝ) ≤ (cellResidualTolerance:ℝ) := by norm_num [cellResidualTolerance]
  have ha6 : a ≤ 6 := hat.trans (htb.trans hb)
  have hd := cell_time_budget_bounds ⟨ha,ha6⟩
  have hz0 : 0 ≤ (cellResidualTolerance:ℝ)*(t-a) := mul_nonneg hq (sub_nonneg.mpr hat)
  have hz1 : (cellResidualTolerance:ℝ)*(t-a) ≤ 1 := by
    norm_num [cellResidualTolerance]
    linarith
  have he := exp_small_linear_bound hz0 hz1
  have hm := mul_le_mul_of_nonneg_right hd.2.2 hz0
  calc
    _ ≤ (1+cellTimeBudget a)*(1+2*((cellResidualTolerance:ℝ)*(t-a)))-1 := by gcongr; linarith [hd.1]
    _ ≤ cellTimeBudget a+4*((cellResidualTolerance:ℝ)*(t-a)) := by nlinarith
    _ ≤ cellTimeBudget a+4*((cellResidualTolerance:ℝ)*(b-a)) := by gcongr
    _ = cellTimeBudget b := by unfold cellTimeBudget; ring

theorem finite_cell_coordinate_left (c : FiniteTurnCellData) : c.coordinate (c.left:ℝ)=-1 := by
  unfold FiniteTurnCellData.coordinate FiniteTurnCellData.midpoint
  push_cast
  field_simp [(finite_cell_radius_positive c).ne']
  ring

theorem finite_cell_coordinate_right (c : FiniteTurnCellData) : c.coordinate (c.right:ℝ)=1 := by
  unfold FiniteTurnCellData.coordinate FiniteTurnCellData.midpoint FiniteTurnCellData.right
  push_cast
  field_simp [(finite_cell_radius_positive c).ne']
  ring

theorem finite_cell_approximation_left (c : FiniteTurnCellData) :
    c.approximation (c.left:ℝ)=anchorReal c.leftAnchor := by
  ext i j
  change (1/(2:ℝ)^cellBits)*integerPolynomial (c.propagator i j) (c.coordinate (c.left:ℝ))=
    (integerPolynomialAt (c.propagator i j) (-1):ℝ)/(cellDenominator:ℝ)
  rw [finite_cell_coordinate_left,integer_polynomial_at_cast,cell_denominator_cast]
  norm_num only [Int.cast_neg,Int.cast_one]
  ring

theorem finite_cell_approximation_right (c : FiniteTurnCellData) :
    c.approximation (c.right:ℝ)=anchorReal c.rightAnchor := by
  ext i j
  change (1/(2:ℝ)^cellBits)*integerPolynomial (c.propagator i j) (c.coordinate (c.right:ℝ))=
    (integerPolynomialAt (c.propagator i j) 1:ℝ)/(cellDenominator:ℝ)
  rw [finite_cell_coordinate_right,integer_polynomial_at_cast,cell_denominator_cast]
  norm_num only [Int.cast_one]
  ring

theorem finite_cell_left_lt_right (c : FiniteTurnCellData) : (c.left:ℝ)<(c.right:ℝ) := by
  have h := finite_cell_radius_positive c
  unfold FiniteTurnCellData.right
  push_cast
  linarith

theorem finite_cell_all_point_error (F : ℝ → Mat4)
    (hF : ∀ N,HasDerivAt F (Bosonic.finiteTurnNGenerator originalFiniteTurn N*F N) N)
    (c : FiniteTurnCellData) (hc : c.Valid)
    (hi : ‖(c.approximation (c.left:ℝ))⁻¹*F (c.left:ℝ)-1‖ ≤ cellTimeBudget (c.left:ℝ)) :
    ∀ N ∈ Icc (c.left:ℝ) (c.right:ℝ),
      ‖(c.approximation N)⁻¹*F N-1‖ ≤ cellTimeBudget (c.right:ℝ) ∧
      ‖F N-c.approximation N‖ ≤ (finiteCellPropagatorBound c:ℝ)*cellTimeBudget (c.right:ℝ) := by
  have h := original_relative_residual_bound F c.approximation (Bosonic.finiteTurnNGenerator originalFiniteTurn)
    (fun N => deriv c.approximation N-Bosonic.finiteTurnNGenerator originalFiniteTurn N*c.approximation N)
    (c.left:ℝ) (c.right:ℝ) (cellResidualTolerance:ℝ) (cellTimeBudget (c.left:ℝ)) (fun N _ => hF N)
    (fun N _ => by simpa only [add_sub_cancel] using (finite_cell_approximation_derivative c N).differentiableAt.hasDerivAt)
    (fun N hN => finite_cell_invertible c hc hN)
    (fun N hN => finite_cell_original_residual_bound c hc hN) hi
  intro N hN
  have hleft : (-6:ℝ) ≤ (c.left:ℝ) := by exact_mod_cast hc.2.2.1
  have hright : (c.right:ℝ) ≤ 6 := by exact_mod_cast hc.2.2.2.1
  have hb := cell_time_budget_step hleft hN.1 hN.2 hright
  have hrel := (h N hN).1.trans hb
  refine ⟨hrel,?_⟩
  calc
    _ ≤ ‖c.approximation N‖*((1+cellTimeBudget (c.left:ℝ))*Real.exp ((cellResidualTolerance:ℝ)*(N-(c.left:ℝ)))-1) := (h N hN).2
    _ ≤ ‖c.approximation N‖*cellTimeBudget (c.right:ℝ) := mul_le_mul_of_nonneg_left hb (norm_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_right (finite_cell_P_bound c hN) ((norm_nonneg _).trans hrel)

theorem anchored_cell_chain_error (F : ℝ → Mat4)
    (hF : ∀ N,HasDerivAt F (Bosonic.finiteTurnNGenerator originalFiniteTurn N*F N) N)
    (a b : ℚ) (A B : IntegerMatrixAnchor) (cells : List FiniteTurnCellData)
    (hlink : AnchoredCellChain a A b B cells) (hv : ∀ c ∈ cells,c.Valid)
    (hi : ‖(anchorReal A)⁻¹*F (a:ℝ)-1‖ ≤ cellTimeBudget (a:ℝ)) :
    (‖(anchorReal B)⁻¹*F (b:ℝ)-1‖ ≤ cellTimeBudget (b:ℝ)) ∧
    ∀ c ∈ cells,∀ N ∈ Icc (c.left:ℝ) (c.right:ℝ),
      ‖(c.approximation N)⁻¹*F N-1‖ ≤ cellTimeBudget (c.right:ℝ) ∧
      ‖F N-c.approximation N‖ ≤ (finiteCellPropagatorBound c:ℝ)*cellTimeBudget (c.right:ℝ) := by
  induction cells generalizing a A with
  | nil =>
    rcases hlink with ⟨hab,hAB⟩
    have he := anchor_real_eq hAB
    refine ⟨?_,by simp⟩
    simpa only [hab,he] using hi
  | cons c cells ih =>
    rcases hlink with ⟨hleft,hstart,htail⟩
    have hc := hv c (by simp)
    have hci : ‖(c.approximation (c.left:ℝ))⁻¹*F (c.left:ℝ)-1‖ ≤ cellTimeBudget (c.left:ℝ) := by
      rw [finite_cell_approximation_left,anchor_real_eq hstart,hleft]
      exact hi
    have hcell := finite_cell_all_point_error F hF c hc hci
    have hnext : ‖(anchorReal c.rightAnchor)⁻¹*F (c.right:ℝ)-1‖ ≤ cellTimeBudget (c.right:ℝ) := by
      rw [← finite_cell_approximation_right]
      exact (hcell (c.right:ℝ) ⟨(finite_cell_left_lt_right c).le,le_rfl⟩).1
    have hrest := ih c.right c.rightAnchor htail (fun d hd => hv d (by simp [hd])) hnext
    refine ⟨hrest.1,?_⟩
    intro d hd N hN
    rcases List.mem_cons.mp hd with rfl|hd
    · exact hcell N hN
    · exact hrest.2 d hd N hN

end Mukanov

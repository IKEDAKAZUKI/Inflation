import Mukanov.Bosonic.OriginalFiniteTurnBenchmarks

/-! Sharper original-cell enclosures before the observation surface. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 200000
set_option maxHeartbeats 50000000
namespace Mukanov.Bosonic
open Set FockTraceClass
open scoped Matrix.Norms.L2Operator

def earlyTransientTime : ℚ := -441/80
def earlyTransientError : ℚ := 1/10^15

def refinedInitialFrame : MatrixInterval :=
  originalCell0192.solutionInterval originalInitialTimeInterval earlyTransientError

def earlyTransientFrame : MatrixInterval :=
  originalCell0194.solutionInterval (DyadicInterval.point earlyTransientTime) earlyTransientError

def earlyTransientCovariance : MatrixInterval :=
  certificateCovarianceInterval (certificateReferenceInterval earlyTransientFrame refinedInitialFrame)

def earlyTransientXiInterval : DyadicInterval :=
  ((earlyTransientCovariance (0,0) (0,1)).rmul 128 (earlyTransientCovariance (0,1) (1,0))).sub
    ((earlyTransientCovariance (0,1) (0,1)).rmul 128 (earlyTransientCovariance (0,0) (1,0)))

theorem refined_original_point_enclosure (c : FiniteTurnCellData) (hc : c ∈ originalCells)
    (T : DyadicInterval) (e : ℚ) (hwin : c.left ≤ T.lo ∧ T.hi ≤ c.right)
    (hnum : finiteCellPropagatorBound c*(4*cellResidualTolerance*(c.right+6)) ≤ e)
    {N : ℝ} (ht : T.Contains N) :
    (c.solutionInterval T e).Contains (finiteTurnCertificateFrame originalFiniteTurn N) := by
  have hN := finite_cell_interval_membership c hwin ht
  have he := (original_cells_uniform_error c hc N hN).2
  have hbound : (finiteCellPropagatorBound c:ℝ)*cellTimeBudget (c.right:ℝ) ≤ (e:ℝ) := by
    unfold cellTimeBudget
    exact_mod_cast hnum
  exact finite_cell_solution_interval c (finiteTurnCertificateFrame originalFiniteTurn) ht (he.trans hbound)

theorem refined_initial_error_checked :
    finiteCellPropagatorBound originalCell0192*(4*cellResidualTolerance*(originalCell0192.right+6)) ≤ earlyTransientError := by decide +kernel

theorem early_transient_error_checked :
    finiteCellPropagatorBound originalCell0194*(4*cellResidualTolerance*(originalCell0194.right+6)) ≤ earlyTransientError := by decide +kernel

theorem early_transient_cell_checked :
    originalCell0194.left ≤ earlyTransientTime ∧ earlyTransientTime ≤ originalCell0194.right := by decide +kernel

theorem refined_initial_frame_sound : refinedInitialFrame.Contains
    (finiteTurnCertificateFrame originalFiniteTurn (finiteN originalFiniteTurn.epsilon 250)) :=
  refined_original_point_enclosure originalCell0192 original_cell_0192_member _ _ initial_time_in_cell
    refined_initial_error_checked (original_preparation_time_enclosure 250 (by norm_num) _ original_initial_time_checked)

theorem early_transient_cell_member : originalCell0194 ∈ originalCells :=
  show originalCells[194]'(by decide +kernel) ∈ originalCells from List.getElem_mem _

theorem early_transient_frame_sound : earlyTransientFrame.Contains
    (finiteTurnCertificateFrame originalFiniteTurn (earlyTransientTime:ℝ)) :=
  refined_original_point_enclosure originalCell0194 early_transient_cell_member _ _
    early_transient_cell_checked early_transient_error_checked (DyadicInterval.point_sound earlyTransientTime)

theorem early_transient_Xi_sound : earlyTransientXiInterval.Contains (finiteTurnXi originalFiniteTurn (earlyTransientTime:ℝ)) := by
  have h := certificate_covariance_interval_sound
    (certificate_reference_interval_sound early_transient_frame_sound refined_initial_frame_sound)
  have he := DyadicInterval.sub_sound (DyadicInterval.rmul_sound 128 (h (0,0) (0,1)) (h (0,1) (1,0)))
    (DyadicInterval.rmul_sound 128 (h (0,1) (0,1)) (h (0,0) (1,0)))
  exact he

theorem early_transient_Xi_upper_checked : earlyTransientXiInterval.hi < (-1/10^12:ℚ) := by decide +kernel

theorem original_early_transient_Xi_negative : finiteTurnXi originalFiniteTurn (earlyTransientTime:ℝ)<0 := by
  have h : (earlyTransientXiInterval.hi:ℝ)<(-1/10^12:ℝ) := by
    simpa only [Rat.cast_div,Rat.cast_neg,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_one] using
      (Rat.cast_lt (K := ℝ)).mpr early_transient_Xi_upper_checked
  linarith [early_transient_Xi_sound.2]

theorem original_early_transient_purity_derivative_positive :
    0<deriv (finiteTurnOperatorPurity originalFiniteTurn) (earlyTransientTime:ℝ) := by
  have h := original_purity_derivative_nonpositive_iff (earlyTransientTime:ℝ)
  exact lt_of_not_ge (fun hd => not_le_of_gt original_early_transient_Xi_negative (h.mp hd))

theorem early_transient_chronology_checked :
    originalInitialTimeInterval.hi < earlyTransientTime ∧
      earlyTransientTime < originalReplacementTimeInterval.lo ∧ earlyTransientTime < 6 := by decide +kernel

theorem original_early_transient_chronology :
    finiteN originalFiniteTurn.epsilon 250 < (earlyTransientTime:ℝ) ∧
      (earlyTransientTime:ℝ) < finiteN originalFiniteTurn.epsilon 20 ∧ (earlyTransientTime:ℝ) < 6 := by
  have hi := (original_preparation_time_enclosure 250 (by norm_num) _ original_initial_time_checked).2
  have hl := (original_preparation_time_enclosure 20 (by norm_num) _ original_replacement_time_checked).1
  have ha := (Rat.cast_lt (K := ℝ)).mpr early_transient_chronology_checked.1
  have hb := (Rat.cast_lt (K := ℝ)).mpr early_transient_chronology_checked.2.1
  have hc := (Rat.cast_lt (K := ℝ)).mpr early_transient_chronology_checked.2.2
  exact ⟨hi.trans_lt ha,hb.trans_le hl,by simpa only [Rat.cast_ofNat] using hc⟩

/-- The observation monotonicity cannot be extended to the initial surface. -/
theorem original_not_antitone_from_initial :
    ¬ AntitoneOn (finiteTurnOperatorPurity originalFiniteTurn)
      (Icc (finiteN originalFiniteTurn.epsilon 250) 6) := by
  intro h
  have hd := h.derivWithin_nonpos (x := (earlyTransientTime:ℝ))
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds original_early_transient_chronology.1
    original_early_transient_chronology.2.2)] at hd
  exact not_le_of_gt original_early_transient_purity_derivative_positive hd

end Mukanov.Bosonic

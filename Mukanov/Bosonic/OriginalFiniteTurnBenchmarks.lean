import Mukanov.FiniteTurn.OriginalPointData
import Mukanov.FiniteTurn.OriginalCellChain
import Mukanov.Bosonic.PhysicalTimeDivisibility

/-! Closed original finite-turn root and entanglement-recovery certificates.
All numerical premises are discharged by the rational data and kernel checks. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mukanov.Bosonic
open FockTraceClass Set
open scoped Matrix.Norms.L2Operator

theorem accepted_original_point_enclosure (c : FiniteTurnCellData)
    (hc : c ∈ originalCells) (T : DyadicInterval)
    (hwin : c.left ≤ T.lo ∧ T.hi ≤ c.right)
    (hnum : finiteCellPropagatorBound c*(4*cellResidualTolerance*(c.right+6)) ≤ originalPointError)
    {N : ℝ} (ht : T.Contains N) :
    (c.solutionInterval T originalPointError).Contains (finiteTurnCertificateFrame originalFiniteTurn N) := by
  have hN := finite_cell_interval_membership c hwin ht
  have he := (original_cells_uniform_error c hc N hN).2
  have hbound : (finiteCellPropagatorBound c:ℝ)*cellTimeBudget (c.right:ℝ) ≤ (originalPointError:ℝ) := by
    unfold cellTimeBudget
    exact_mod_cast hnum
  exact finite_cell_solution_interval c _ ht (he.trans hbound)

theorem original_initial_frame_enclosure : initialFrameInterval.Contains
    (finiteTurnCertificateFrame originalFiniteTurn (finiteN originalFiniteTurn.epsilon 250)) :=
  accepted_original_point_enclosure originalCell0192 original_cell_0192_member _ initial_time_in_cell
    original_cell_0192_error_checked (original_preparation_time_enclosure 250 (by norm_num) _ original_initial_time_checked)

theorem original_replacement_frame_enclosure : replacementFrameInterval.Contains
    (finiteTurnCertificateFrame originalFiniteTurn (finiteN originalFiniteTurn.epsilon 20)) :=
  accepted_original_point_enclosure originalCell0473 original_cell_0473_member _ replacement_time_in_cell
    original_cell_0473_error_checked (original_preparation_time_enclosure 20 (by norm_num) _ original_replacement_time_checked)

theorem root_one_lower_actual_frame_enclosure : root_one_lowerFrameInterval.Contains
    (finiteTurnCertificateFrame originalFiniteTurn (originalRootOneLower:ℝ)) :=
  accepted_original_point_enclosure originalCell0517 original_cell_0517_member _ root_one_lower_time_in_cell
    original_cell_0517_error_checked (DyadicInterval.point_sound originalRootOneLower)

theorem root_one_lower_actual_response_enclosure : root_one_lowerResponseInterval.Contains
    (finiteTurnResponseDet originalFiniteTurn (originalRootOneLower:ℝ)) :=
  certificate_response_interval_sound root_one_lower_actual_frame_enclosure original_replacement_frame_enclosure

theorem root_one_upper_actual_frame_enclosure : root_one_upperFrameInterval.Contains
    (finiteTurnCertificateFrame originalFiniteTurn (originalRootOneUpper:ℝ)) :=
  accepted_original_point_enclosure originalCell0517 original_cell_0517_member _ root_one_upper_time_in_cell
    original_cell_0517_error_checked (DyadicInterval.point_sound originalRootOneUpper)

theorem root_one_upper_actual_response_enclosure : root_one_upperResponseInterval.Contains
    (finiteTurnResponseDet originalFiniteTurn (originalRootOneUpper:ℝ)) :=
  certificate_response_interval_sound root_one_upper_actual_frame_enclosure original_replacement_frame_enclosure

theorem root_two_lower_actual_frame_enclosure : root_two_lowerFrameInterval.Contains
    (finiteTurnCertificateFrame originalFiniteTurn (originalRootTwoLower:ℝ)) :=
  accepted_original_point_enclosure originalCell0537 original_cell_0537_member _ root_two_lower_time_in_cell
    original_cell_0537_error_checked (DyadicInterval.point_sound originalRootTwoLower)

theorem root_two_lower_actual_response_enclosure : root_two_lowerResponseInterval.Contains
    (finiteTurnResponseDet originalFiniteTurn (originalRootTwoLower:ℝ)) :=
  certificate_response_interval_sound root_two_lower_actual_frame_enclosure original_replacement_frame_enclosure

theorem root_two_upper_actual_frame_enclosure : root_two_upperFrameInterval.Contains
    (finiteTurnCertificateFrame originalFiniteTurn (originalRootTwoUpper:ℝ)) :=
  accepted_original_point_enclosure originalCell0537 original_cell_0537_member _ root_two_upper_time_in_cell
    original_cell_0537_error_checked (DyadicInterval.point_sound originalRootTwoUpper)

theorem root_two_upper_actual_response_enclosure : root_two_upperResponseInterval.Contains
    (finiteTurnResponseDet originalFiniteTurn (originalRootTwoUpper:ℝ)) :=
  certificate_response_interval_sound root_two_upper_actual_frame_enclosure original_replacement_frame_enclosure

theorem final_actual_frame_enclosure : finalFrameInterval.Contains
    (finiteTurnCertificateFrame originalFiniteTurn (6:ℝ)) :=
  accepted_original_point_enclosure originalCell0617 original_cell_0617_member _ final_time_in_cell
    original_cell_0617_error_checked (DyadicInterval.point_sound 6)

theorem final_actual_response_enclosure : finalResponseInterval.Contains
    (finiteTurnResponseDet originalFiniteTurn (6:ℝ)) :=
  certificate_response_interval_sound final_actual_frame_enclosure original_replacement_frame_enclosure

theorem original_root_one_endpoint_signs :
    0<finiteTurnResponseDet originalFiniteTurn (originalRootOneLower:ℝ) ∧
    finiteTurnResponseDet originalFiniteTurn (originalRootOneUpper:ℝ)<0 := by
  have h1 : (1/100000:ℝ) ≤ (root_one_lowerResponseInterval.lo:ℝ) := by
    simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_one,Rat.cast_neg] using
      ((Rat.cast_le (K := ℝ)).mpr original_root_one_lower_positive)
  have h2 : (root_one_upperResponseInterval.hi:ℝ) ≤ (-1/20000:ℝ) := by
    simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_one,Rat.cast_neg] using
      ((Rat.cast_le (K := ℝ)).mpr original_root_one_upper_negative)
  exact ⟨by linarith [root_one_lower_actual_response_enclosure.1],
    by linarith [root_one_upper_actual_response_enclosure.2]⟩

theorem original_root_two_endpoint_signs :
    finiteTurnResponseDet originalFiniteTurn (originalRootTwoLower:ℝ)<0 ∧
    0<finiteTurnResponseDet originalFiniteTurn (originalRootTwoUpper:ℝ) := by
  have h1 : (root_two_lowerResponseInterval.hi:ℝ) ≤ (-1/25000:ℝ) := by
    simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_one,Rat.cast_neg] using
      ((Rat.cast_le (K := ℝ)).mpr original_root_two_lower_negative)
  have h2 : (1/25000:ℝ) ≤ (root_two_upperResponseInterval.lo:ℝ) := by
    simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_one,Rat.cast_neg] using
      ((Rat.cast_le (K := ℝ)).mpr original_root_two_upper_positive)
  exact ⟨by linarith [root_two_lower_actual_response_enclosure.2],
    by linarith [root_two_upper_actual_response_enclosure.1]⟩

theorem root_one_window_actual_frame_enclosure {N : ℝ}
    (hN : N ∈ Icc ((originalRootOneInterval).lo:ℝ) ((originalRootOneInterval).hi:ℝ)) :
    root_one_windowFrameInterval.Contains (finiteTurnCertificateFrame originalFiniteTurn N) :=
  accepted_original_point_enclosure originalCell0517 original_cell_0517_member _ root_one_window_time_in_cell
    original_cell_0517_error_checked hN

theorem root_one_actual_slope_enclosure {N : ℝ}
    (hN : N ∈ Icc ((originalRootOneInterval).lo:ℝ) ((originalRootOneInterval).hi:ℝ)) :
    root_oneSlopeInterval.Contains (responseSlopeFactor (finiteTurnFlow originalFiniteTurn (finiteTurnAtEfold originalFiniteTurn N))) :=
  MatrixInterval.responseSlope_sound cellBits
    (certificate_replacement_interval_sound (root_one_window_actual_frame_enclosure hN) original_replacement_frame_enclosure)

theorem root_two_window_actual_frame_enclosure {N : ℝ}
    (hN : N ∈ Icc ((originalRootTwoInterval).lo:ℝ) ((originalRootTwoInterval).hi:ℝ)) :
    root_two_windowFrameInterval.Contains (finiteTurnCertificateFrame originalFiniteTurn N) :=
  accepted_original_point_enclosure originalCell0537 original_cell_0537_member _ root_two_window_time_in_cell
    original_cell_0537_error_checked hN

theorem root_two_actual_slope_enclosure {N : ℝ}
    (hN : N ∈ Icc ((originalRootTwoInterval).lo:ℝ) ((originalRootTwoInterval).hi:ℝ)) :
    root_twoSlopeInterval.Contains (responseSlopeFactor (finiteTurnFlow originalFiniteTurn (finiteTurnAtEfold originalFiniteTurn N))) :=
  MatrixInterval.responseSlope_sound cellBits
    (certificate_replacement_interval_sound (root_two_window_actual_frame_enclosure hN) original_replacement_frame_enclosure)

theorem original_root_one_derivative_negative {N : ℝ}
    (hN : N ∈ Icc (originalRootOneLower:ℝ) (originalRootOneUpper:ℝ)) :
    deriv (finiteTurnResponseDet originalFiniteTurn) N<0 := by
  rw [(finite_turn_original_response_derivative originalFiniteTurn N).deriv]
  have hb : (root_oneSlopeInterval.hi:ℝ) ≤ (-3/100:ℝ) := by
    simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_one,Rat.cast_neg] using
      ((Rat.cast_le (K := ℝ)).mpr original_root_one_slope_checked)
  have hs := (root_one_actual_slope_enclosure hN).2
  exact mul_neg_of_pos_of_neg (original_finite_turn_profile_pos N) (by linarith)

theorem original_root_two_derivative_positive {N : ℝ}
    (hN : N ∈ Icc (originalRootTwoLower:ℝ) (originalRootTwoUpper:ℝ)) :
    0<deriv (finiteTurnResponseDet originalFiniteTurn) N := by
  rw [(finite_turn_original_response_derivative originalFiniteTurn N).deriv]
  have hb : (3/10:ℝ) ≤ (root_twoSlopeInterval.lo:ℝ) := by
    simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_one,Rat.cast_neg] using
      ((Rat.cast_le (K := ℝ)).mpr original_root_two_slope_checked)
  have hs := (root_two_actual_slope_enclosure hN).1
  exact mul_pos (original_finite_turn_profile_pos N) (by linarith)

/-- The first listed rational bracket contains exactly one original response root. -/
theorem original_root_one_bracket_unique :
    ∃! N : ℝ,N ∈ Icc (originalRootOneLower:ℝ) (originalRootOneUpper:ℝ) ∧ finiteTurnResponseDet originalFiniteTurn N=0 := by
  have hab : (originalRootOneLower:ℝ) ≤ (originalRootOneUpper:ℝ) := by norm_num [originalRootOneLower,originalRootOneUpper]
  have hmono : StrictAntiOn (finiteTurnResponseDet originalFiniteTurn)
      (Icc (originalRootOneLower:ℝ) (originalRootOneUpper:ℝ)) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) (finite_turn_response_continuous _).continuousOn
      (fun N hN => original_root_one_derivative_negative (interior_subset hN))
  obtain ⟨N,hN,hzero⟩ := intermediate_value_Icc' hab (finite_turn_response_continuous originalFiniteTurn).continuousOn
    ⟨original_root_one_endpoint_signs.2.le,original_root_one_endpoint_signs.1.le⟩
  change ∃! N : ℝ,N ∈ Icc (originalRootOneLower:ℝ) (originalRootOneUpper:ℝ) ∧ finiteTurnResponseDet originalFiniteTurn N=0
  refine ⟨N,⟨hN,hzero⟩,?_⟩
  intro y hy
  exact hmono.injOn hy.1 hN (hy.2.trans hzero.symm)

/-- The second listed rational bracket contains exactly one original response root. -/
theorem original_root_two_bracket_unique :
    ∃! N : ℝ,N ∈ Icc (originalRootTwoLower:ℝ) (originalRootTwoUpper:ℝ) ∧ finiteTurnResponseDet originalFiniteTurn N=0 := by
  have hab : (originalRootTwoLower:ℝ) ≤ (originalRootTwoUpper:ℝ) := by norm_num [originalRootTwoLower,originalRootTwoUpper]
  have hmono : StrictMonoOn (finiteTurnResponseDet originalFiniteTurn)
      (Icc (originalRootTwoLower:ℝ) (originalRootTwoUpper:ℝ)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) (finite_turn_response_continuous _).continuousOn
      (fun N hN => original_root_two_derivative_positive (interior_subset hN))
  obtain ⟨N,hN,hzero⟩ := intermediate_value_Icc hab (finite_turn_response_continuous originalFiniteTurn).continuousOn
    ⟨original_root_two_endpoint_signs.1.le,original_root_two_endpoint_signs.2.le⟩
  change ∃! N : ℝ,N ∈ Icc (originalRootTwoLower:ℝ) (originalRootTwoUpper:ℝ) ∧ finiteTurnResponseDet originalFiniteTurn N=0
  refine ⟨N,⟨hN,hzero⟩,?_⟩
  intro y hy
  exact hmono.injOn hy.1 hN (hy.2.trans hzero.symm)

/-- Same original replacement response, with rigorous rational endpoints. -/
theorem original_final_response_enclosure :
    (3/10:ℝ) ≤ finiteTurnResponseDet originalFiniteTurn 6 ∧
      finiteTurnResponseDet originalFiniteTurn 6 ≤ 31/100 := by
  have h1 : (3/10:ℝ) ≤ (finalResponseInterval.lo:ℝ) := by
    simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_one,Rat.cast_neg] using
      ((Rat.cast_le (K := ℝ)).mpr original_final_response_checked.1)
  have h2 : (finalResponseInterval.hi:ℝ) ≤ (31/100:ℝ) := by
    simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_one,Rat.cast_neg] using
      ((Rat.cast_le (K := ℝ)).mpr original_final_response_checked.2)
  exact ⟨h1.trans final_actual_response_enclosure.1,final_actual_response_enclosure.2.trans h2⟩

theorem original_retained_environment_determinant_bound :
    Matrix.det (finiteTurnEnvironmentCovariance originalFiniteTurn) ≤ 9/25 := by
  have h := (certificate_environment_interval_sound original_initial_frame_enclosure original_replacement_frame_enclosure).2
  have hc : (originalEnvironmentDetInterval.hi:ℝ) ≤ (9/25:ℝ) := by
    simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_one,Rat.cast_neg] using
      ((Rat.cast_le (K := ℝ)).mpr original_environment_determinant_checked)
  exact h.trans hc

/-- Entanglement transmission has returned at the original N_f=6 endpoint. -/
theorem original_final_replacement_not_EB :
    ¬ (finiteTurnReplacementChannel originalFiniteTurn (finiteTurnAtEfold originalFiniteTurn 6)).IsEntanglementBreaking := by
  let x := finiteTurnAtEfold originalFiniteTurn 6
  let tau := finiteTurnResponseDet originalFiniteTurn 6
  have ht : (3/10:ℝ) ≤ tau ∧ tau ≤ 31/100 := original_final_response_enclosure
  have hnu : Real.sqrt (Matrix.det (finiteTurnEnvironmentCovariance originalFiniteTurn)) ≤ 3/5 := by
    have hd := original_retained_environment_determinant_bound
    have hpos := original_covariance_environment_block_positive _
      (finite_turn_reference_covariance_positive originalFiniteTurn finiteTurnReplacement)
    have hnonneg : 0 ≤ Matrix.det (finiteTurnEnvironmentCovariance originalFiniteTurn) := hpos.det_pos.le
    have hs := Real.sq_sqrt hnonneg
    nlinarith [Real.sqrt_nonneg (Matrix.det (finiteTurnEnvironmentCovariance originalFiniteTurn))]
  have hnoise := msChannelNoise_y_identity (sigmaE := finiteTurnEnvironmentCovariance originalFiniteTurn)
    (paperSymplectic_topLeft (finite_turn_flow_symplectic originalFiniteTurn x))
  change Real.sqrt (Matrix.det (finiteTurnGaussianData originalFiniteTurn x).Y)=
    Real.sqrt (Matrix.det (finiteTurnEnvironmentCovariance originalFiniteTurn))*|1-tau| at hnoise
  have hys : Real.sqrt (Matrix.det (finiteTurnGaussianData originalFiniteTurn x).Y) ≤ 21/50 := by
    rw [hnoise,abs_of_nonneg (show 0 ≤ 1-tau by linarith)]
    calc
      _ ≤ (3/5:ℝ)*(7/10) := mul_le_mul hnu (by linarith) (by linarith)
        (by norm_num : (0:ℝ) ≤ 3/5)
      _ = _ := by norm_num
  intro heb
  have hs := (actual_gaussian_eb_iff_scalar (finiteTurnReplacementChannel originalFiniteTurn x)
    (finiteTurnGaussianData originalFiniteTurn x)
    (finite_turn_original_channel_weyl originalFiniteTurn x)
    (finite_turn_gaussian_physical originalFiniteTurn x)).mp heb
  change (1+|tau|)/2 ≤ Real.sqrt (Matrix.det (finiteTurnGaussianData originalFiniteTurn x).Y) at hs
  rw [abs_of_nonneg (show 0 ≤ tau by linarith)] at hs
  linarith

/-- Unconditional operator-level finite-energy witness, using exactly n=1/5. -/
theorem original_late_negativity_positive :
    0<Real.log ‖(finiteTurnReplacementChannel originalFiniteTurn
      (finiteTurnAtEfold originalFiniteTurn 6)).sourceTMSVOutputPT (1/5) (by norm_num)‖ :=
  (actual_gaussian_source_log_positive_iff_not_eb
    (finiteTurnReplacementChannel originalFiniteTurn (finiteTurnAtEfold originalFiniteTurn 6))
    (finiteTurnGaussianData originalFiniteTurn (finiteTurnAtEfold originalFiniteTurn 6))
    (finite_turn_original_channel_weyl originalFiniteTurn (finiteTurnAtEfold originalFiniteTurn 6))
    (finite_turn_gaussian_physical originalFiniteTurn (finiteTurnAtEfold originalFiniteTurn 6))
    (1/5) (by norm_num)).mpr original_final_replacement_not_EB

/-- The same original uninterrupted curvature state has a certified endpoint determinant. -/
theorem original_final_curvature_determinant_enclosure :
    (1564/1000:ℝ) ≤ finiteTurnCurvatureDeterminant originalFiniteTurn 6 ∧
      finiteTurnCurvatureDeterminant originalFiniteTurn 6 ≤ 1565/1000 := by
  have h := MatrixInterval.blockDet_sound cellBits 0
    (certificate_covariance_interval_sound
      (certificate_reference_interval_sound final_actual_frame_enclosure original_initial_frame_enclosure))
  have hh : originalFinalCurvatureDetInterval.Contains (finiteTurnCurvatureDeterminant originalFiniteTurn 6) := by
    simpa only [originalFinalCurvatureDetInterval,finiteTurnCurvatureDeterminant,Matrix.det_fin_two,block11] using h
  have hlo : (1564/1000:ℝ) ≤ (originalFinalCurvatureDetInterval.lo:ℝ) := by
    simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_one,Rat.cast_neg] using
      ((Rat.cast_le (K := ℝ)).mpr original_final_curvature_det_checked.1)
  have hhi : (originalFinalCurvatureDetInterval.hi:ℝ) ≤ (1565/1000:ℝ) := by
    simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_one,Rat.cast_neg] using
      ((Rat.cast_le (K := ℝ)).mpr original_final_curvature_det_checked.2)
  exact ⟨hlo.trans hh.1,hh.2.trans hhi⟩

/-- A rigorous rounding window for the actual squared-trace purity at N_f=6. -/
theorem original_final_operator_purity_enclosure :
    (799/2000:ℝ)<finiteTurnOperatorPurity originalFiniteTurn 6 ∧
      finiteTurnOperatorPurity originalFiniteTurn 6<801/2000 := by
  have hD := original_final_curvature_determinant_enclosure
  have hp := finite_turn_curvature_determinant_positive originalFiniteTurn 6
  have hs := Real.sq_sqrt hp.le
  have hn := Real.sqrt_nonneg (finiteTurnCurvatureDeterminant originalFiniteTurn 6)
  have hlo : (5/4:ℝ)<Real.sqrt (finiteTurnCurvatureDeterminant originalFiniteTurn 6) := by nlinarith
  have hhi : Real.sqrt (finiteTurnCurvatureDeterminant originalFiniteTurn 6)<1251/1000 := by nlinarith
  have he : finiteTurnOperatorPurity originalFiniteTurn 6=
      1/(2*Real.sqrt (finiteTurnCurvatureDeterminant originalFiniteTurn 6)) := by
    unfold finiteTurnOperatorPurity
    rw [(finite_turn_curvature_purity originalFiniteTurn (finiteTurnAtEfold originalFiniteTurn 6)).2]
    rfl
  rw [he]
  constructor
  · apply (lt_div_iff₀ (show 0<2*Real.sqrt (finiteTurnCurvatureDeterminant originalFiniteTurn 6) by positivity)).mpr
    nlinarith
  · apply (div_lt_iff₀ (show 0<2*Real.sqrt (finiteTurnCurvatureDeterminant originalFiniteTurn 6) by positivity)).mpr
    nlinarith

/-- A certified earlier member of the SAME channel family is entanglement breaking. -/
theorem original_earlier_replacement_EB :
    (finiteTurnReplacementChannel originalFiniteTurn
      (finiteTurnAtEfold originalFiniteTurn (originalRootOneUpper:ℝ))).IsEntanglementBreaking :=
  finite_turn_original_nonpositive_response_eb originalFiniteTurn
    (finiteTurnAtEfold originalFiniteTurn (originalRootOneUpper:ℝ)) original_root_one_endpoint_signs.2.le

/-- No CPTP postprocessing of the certified EB member yields the original late channel. -/
theorem original_recovery_has_no_CPTP_postprocessing (D : FockChannel ℕ ℕ) :
    D.comp (finiteTurnReplacementChannel originalFiniteTurn
      (finiteTurnAtEfold originalFiniteTurn (originalRootOneUpper:ℝ))) ≠
      finiteTurnReplacementChannel originalFiniteTurn (finiteTurnAtEfold originalFiniteTurn 6) := by
  intro he
  apply original_final_replacement_not_EB
  rw [← he]
  exact D.eb_postprocessing _ original_earlier_replacement_EB

/-- Both certified comparison times lie after the original x_Lambda=20 preparation. -/
theorem original_certified_recovery_chronology :
    finiteN originalFiniteTurn.epsilon 20 ≤ (originalRootOneUpper:ℝ) ∧
      (originalRootOneUpper:ℝ) ≤ 6 := by
  have ht := (original_preparation_time_enclosure 20 (by norm_num) _ original_replacement_time_checked).2
  have hc : originalReplacementTimeInterval.hi ≤ originalRootOneUpper ∧ originalRootOneUpper ≤ 6 := by decide +kernel
  have h1 : (originalReplacementTimeInterval.hi:ℝ) ≤ (originalRootOneUpper:ℝ) := by
    simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_one,Rat.cast_neg] using
      ((Rat.cast_le (K := ℝ)).mpr hc.1)
  have h2 : (originalRootOneUpper:ℝ) ≤ (6:ℝ) := by
    simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_one,Rat.cast_neg] using
      ((Rat.cast_le (K := ℝ)).mpr hc.2)
  exact ⟨ht.trans h1,h2⟩

/-- The original channel family fails CP divisibility on its actual physical domain. -/
theorem original_finite_turn_not_CP_divisible :
    ¬ FockChannel.IsCPDivisibleOn (Ici (finiteN originalFiniteTurn.epsilon 20))
      (fun N => finiteTurnReplacementChannel originalFiniteTurn (finiteTurnAtEfold originalFiniteTurn N)) :=
  FockChannel.eb_revival_not_cpDivisibleOn _ original_certified_recovery_chronology.1
    (original_certified_recovery_chronology.1.trans original_certified_recovery_chronology.2)
    original_certified_recovery_chronology.2 original_earlier_replacement_EB original_final_replacement_not_EB

/-- The exact finite-energy source loses and later recovers entanglement. -/
theorem original_finite_energy_loss_and_recovery :
    Real.log ‖(finiteTurnReplacementChannel originalFiniteTurn
      (finiteTurnAtEfold originalFiniteTurn (originalRootOneUpper:ℝ))).sourceTMSVOutputPT (1/5) (by norm_num)‖=0 ∧
    0<Real.log ‖(finiteTurnReplacementChannel originalFiniteTurn
      (finiteTurnAtEfold originalFiniteTurn 6)).sourceTMSVOutputPT (1/5) (by norm_num)‖ :=
  ⟨FockChannel.eb_source_tmsv_log_zero _ original_earlier_replacement_EB (1/5) (by norm_num),
    original_late_negativity_positive⟩

end Mukanov.Bosonic

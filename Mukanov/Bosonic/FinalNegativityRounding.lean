import Mukanov.Gaussian.FiniteSourceInvariants
import Mukanov.Analysis.IntervalTwo
import Mukanov.Symplectic.FrequencyEnclosure
import Mukanov.Bosonic.OriginalFiniteTurnBenchmarks

/-! A closed rounding certificate for the same original n=1/5 partial
transpose trace norm at N=6, with the entropy state retained at x=20. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
namespace Mukanov.Bosonic

def finalFifthGaussian : GaussianChannel1 :=
  finiteTurnGaussianData originalFiniteTurn (finiteTurnAtEfold originalFiniteTurn 6)

def finalResponseMatrixInterval : MatrixInterval :=
  certificateReplacementInterval finalFrameInterval replacementFrameInterval

def finalXInterval : IntervalTwo.IMatrix := IntervalTwo.block finalResponseMatrixInterval 0 0

def finalBInterval : IntervalTwo.IMatrix := IntervalTwo.block finalResponseMatrixInterval 0 1

def retainedEInterval : IntervalTwo.IMatrix := IntervalTwo.block
  (certificateCovarianceInterval (certificateReferenceInterval replacementFrameInterval initialFrameInterval)) 1 1

def finalYInterval : IntervalTwo.IMatrix :=
  IntervalTwo.mul (IntervalTwo.mul finalBInterval retainedEInterval) (IntervalTwo.transpose finalBInterval)

def finalXXInterval : IntervalTwo.IMatrix := IntervalTwo.mul finalXInterval (IntervalTwo.transpose finalXInterval)

def finalFifthSystemInterval : IntervalTwo.IMatrix := IntervalTwo.add (IntervalTwo.scale (7/10) finalXXInterval) finalYInterval

def finalFifthSchurInterval : IntervalTwo.IMatrix := IntervalTwo.add finalYInterval (IntervalTwo.scale (5/14) finalXXInterval)

def finalFifthDeltaInterval : DyadicInterval :=
  ((IntervalTwo.det finalFifthSystemInterval).radd 128 (DyadicInterval.point (49/100))).radd 128
    ((IntervalTwo.det finalXInterval).scale (12/25))

def finalFifthDetInterval : DyadicInterval := (IntervalTwo.det finalFifthSchurInterval).scale (49/100)

theorem final_X_interval_sound : IntervalTwo.Contains finalXInterval finalFifthGaussian.X :=
  IntervalTwo.block_sound (certificate_replacement_interval_sound final_actual_frame_enclosure original_replacement_frame_enclosure) 0 0

theorem final_B_interval_sound : IntervalTwo.Contains finalBInterval
    (environmentBlock (finiteTurnFlow originalFiniteTurn (finiteTurnAtEfold originalFiniteTurn 6))) :=
  IntervalTwo.block_sound (certificate_replacement_interval_sound final_actual_frame_enclosure original_replacement_frame_enclosure) 0 1

theorem retained_E_interval_sound : IntervalTwo.Contains retainedEInterval
    (finiteTurnEnvironmentCovariance originalFiniteTurn) := by
  have h := IntervalTwo.block_sound
    (certificate_covariance_interval_sound
      (certificate_reference_interval_sound original_replacement_frame_enclosure original_initial_frame_enclosure)) 1 1
  have he : finiteTurnNFundamental originalFiniteTurn (finiteN originalFiniteTurn.epsilon 20)=
      finiteTurnFundamental originalFiniteTurn 20 := by
    rw [finiteTurnNFundamental,finiteX_finiteN originalFiniteTurn.epsilon_lt_one (by norm_num)]
  rw [he] at h
  exact h

theorem final_Y_interval_sound : IntervalTwo.Contains finalYInterval finalFifthGaussian.Y :=
  IntervalTwo.mul_sound (IntervalTwo.mul_sound final_B_interval_sound retained_E_interval_sound)
    (IntervalTwo.transpose_sound final_B_interval_sound)

theorem final_XX_interval_sound : IntervalTwo.Contains finalXXInterval
    (finalFifthGaussian.X*finalFifthGaussian.X.transpose) :=
  IntervalTwo.mul_sound final_X_interval_sound (IntervalTwo.transpose_sound final_X_interval_sound)

theorem final_fifth_delta_interval_sound : finalFifthDeltaInterval.Contains
    (Sp4.symplecticDelta (fifthSourcePT finalFifthGaussian.toOneModeGaussianData)) := by
  rw [fifth_source_pt_delta]
  have ha := IntervalTwo.det_sound (IntervalTwo.add_sound
    (IntervalTwo.scale_sound (7/10) final_XX_interval_sound) final_Y_interval_sound)
  have hx := DyadicInterval.scale_sound (12/25) (IntervalTwo.det_sound final_X_interval_sound)
  have h := DyadicInterval.radd_sound 128
    (DyadicInterval.radd_sound 128 ha (DyadicInterval.point_sound (49/100))) hx
  simpa only [finalFifthDeltaInterval,finalFifthSystemInterval,Rat.cast_div,Rat.cast_ofNat] using h

theorem final_fifth_determinant_interval_sound : finalFifthDetInterval.Contains
    (Matrix.det (fifthSourcePT finalFifthGaussian.toOneModeGaussianData)) := by
  rw [fifth_source_pt_determinant]
  have h := DyadicInterval.scale_sound (49/100) (IntervalTwo.det_sound
    (IntervalTwo.add_sound final_Y_interval_sound (IntervalTwo.scale_sound (5/14) final_XX_interval_sound)))
  simpa only [finalFifthDetInterval,finalFifthSchurInterval,Rat.cast_div,Rat.cast_ofNat] using h

theorem final_fifth_delta_checked :
    (28496/10000:ℚ) ≤ finalFifthDeltaInterval.lo ∧ finalFifthDeltaInterval.hi ≤ 28509/10000 := by decide +kernel

theorem final_fifth_determinant_checked :
    (5764/10000:ℚ) ≤ finalFifthDetInterval.lo ∧ finalFifthDetInterval.hi ≤ 5769/10000 := by decide +kernel

theorem original_final_fifth_invariants :
    ((28496/10000:ℝ) ≤ Sp4.symplecticDelta (fifthSourcePT finalFifthGaussian.toOneModeGaussianData) ∧
      Sp4.symplecticDelta (fifthSourcePT finalFifthGaussian.toOneModeGaussianData) ≤ 28509/10000) ∧
    ((5764/10000:ℝ) ≤ Matrix.det (fifthSourcePT finalFifthGaussian.toOneModeGaussianData) ∧
      Matrix.det (fifthSourcePT finalFifthGaussian.toOneModeGaussianData) ≤ 5769/10000) := by
  have hd := final_fifth_delta_interval_sound
  have hv := final_fifth_determinant_interval_sound
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · exact (show (28496/10000:ℝ) ≤ (finalFifthDeltaInterval.lo:ℝ) from by simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr final_fifth_delta_checked.1).trans hd.1
  · exact hd.2.trans (show (finalFifthDeltaInterval.hi:ℝ) ≤ (28509/10000:ℝ) from by simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr final_fifth_delta_checked.2)
  · exact (show (5764/10000:ℝ) ≤ (finalFifthDetInterval.lo:ℝ) from by simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr final_fifth_determinant_checked.1).trans hv.1
  · exact hv.2.trans (show (finalFifthDetInterval.hi:ℝ) ≤ (5769/10000:ℝ) from by simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr final_fifth_determinant_checked.2)

/-- The original rounded value 0.07, on the actual fixed-input operator output. -/
theorem original_final_negativity_rounding :
    (13/200:ℝ)<Real.log ‖(finiteTurnReplacementChannel originalFiniteTurn
      (finiteTurnAtEfold originalFiniteTurn 6)).sourceTMSVOutputPT (1/5) (by norm_num)‖ ∧
    Real.log ‖(finiteTurnReplacementChannel originalFiniteTurn
      (finiteTurnAtEfold originalFiniteTurn 6)).sourceTMSVOutputPT (1/5) (by norm_num)‖<(3/40:ℝ) := by
  have hp := (actual_gaussian_source_covariance_positive _ _
    (finite_turn_original_channel_weyl originalFiniteTurn (finiteTurnAtEfold originalFiniteTurn 6))
    (finite_turn_gaussian_physical originalFiniteTurn (finiteTurnAtEfold originalFiniteTurn 6))
    (1/5) (by norm_num)).2
  have hf := Sp4.fifth_frequency_rational_enclosure _ hp
    original_final_fifth_invariants.1 original_final_fifth_invariants.2
  have h := fifth_logarithm_rounding hf
  rw [finite_turn_original_log_negativity]
  exact h

end Mukanov.Bosonic

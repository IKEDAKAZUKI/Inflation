import Mukanov.Bosonic.QSIClockRoot
import Mukanov.Bosonic.HankelEnergyDiagnostic

/-! The original canonical Hankel source now certifies both operational
orderings, with no free diffusion, Wronskian or numerical enclosure inputs. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder ENNReal
namespace Mukanov.Bosonic

def qsiHankelActualEBClock : ℝ≥0∞ :=
  qsiActualEBClock (1/5) (qsiShellDiffusion qsiBenchmarkPhi qsiBenchmarkMomentum)
    (qsiShellDiffusion_isSymm qsiBenchmarkPhi qsiBenchmarkMomentum) qsi_actual_hankel_microscopic_cp

/-- The previously certified negative scalar witness now implies actual EB. -/
theorem qsi_hankel_actual_eb_at_three_tenths :
    (qsiHankelImplemented (3/10) (by norm_num)).IsEntanglementBreaking := by
  apply (qsi_actual_eb_iff_witness _ _ _ _ _ _).mpr
  change gaussianWitness (qsiPatchGaussianData (1/5) (3/10)
    (qsiDiffusionMatrix (qsiShellQQ qsiBenchmarkPhi)
      (qsiShellQP qsiBenchmarkPhi qsiBenchmarkMomentum) (qsiShellPP qsiBenchmarkMomentum))
    (qsiDiffusionMatrix_isSymm _ _ _)) ≤ 0
  rw [qsiEBWitness_eq]
  linarith [qsi_actual_hankel_fixed_time.reverseWitness]

/-- A genuine source-law discrepancy exceeds the tolerance after EB occurs. -/
theorem qsi_hankel_true_error_at_three_tenths :
    let a := qsiShellQQ qsiBenchmarkPhi
    let b := qsiShellQP qsiBenchmarkPhi qsiBenchmarkMomentum
    let c := qsiShellPP qsiBenchmarkMomentum
    let V := qsiStationaryFieldVariance (1/5) a b c
    (1/1000:ℝ) < qsiTrueDiscrepancy (1/5) 10 a b c V (3/10) 15 := by
  dsimp only
  have h := qsi_actual_hankel_fixed_time
  have hm : (0:ℝ) < 1/5 := by norm_num
  have hl : (1/5:ℝ) < 3/2 := by norm_num
  have hV := qsiStationaryFieldVariance_pos hm hl h.microscopicCP
  have low := qsi_true_discrepancy_coherent_lower hm hl (by norm_num : (0:ℝ) ≤ 10)
    (by norm_num : (0:ℝ) ≤ 3/10) (le_refl (3/10:ℝ)) (by norm_num : (3/10:ℝ) ≤ 15)
    hV _ _ _ (qsi_diffusion_real_posSemidef h.microscopicCP)
  apply lt_of_lt_of_le _ low
  have hs := Real.sq_sqrt (le_trans (by norm_num : (0:ℝ) ≤ (7/5)*(1/1000000)) h.reverseLower)
  nlinarith [h.reverseLower,Real.sqrt_nonneg (qsiCoherentLowerSq (1/5) 10
    (qsiStationaryFieldVariance (1/5) (qsiShellQQ qsiBenchmarkPhi)
      (qsiShellQP qsiBenchmarkPhi qsiBenchmarkMomentum) (qsiShellPP qsiBenchmarkMomentum)) (3/10))]

theorem qsi_hankel_energy_log_zero_at_three_tenths (n : ℝ) (hn : 0 < n) :
    Real.log ‖(qsiHankelEnergyInput (3/10) (by norm_num)).sourceTMSVOutputPT n hn‖=0 :=
  (qsi_energy_log_zero_iff_raw_eb _ _ _ _ (by norm_num) _ _ n hn).mpr
    qsi_hankel_actual_eb_at_three_tenths

/-- The physical EB clock lies strictly between the two certified stochastic onsets. -/
theorem qsi_hankel_both_actual_clock_orderings :
    let a := qsiShellQQ qsiBenchmarkPhi
    let b := qsiShellQP qsiBenchmarkPhi qsiBenchmarkMomentum
    let c := qsiShellPP qsiBenchmarkMomentum
    let V := qsiStationaryFieldVariance (1/5) a b c
    qsiSourceAccuracyTime (1/5) 1 a b c V 15 (1/1000) < qsiHankelActualEBClock ∧
      qsiHankelActualEBClock < qsiSourceAccuracyTime (1/5) 10 a b c V 15 (1/1000) := by
  obtain ⟨T,hT,hz,hforward,hleft,hright,hreverse⟩ := qsi_actual_hankel_clock_orderings
  have hc := qsi_actual_clock_of_root (1/5) _ _ _ T qsi_actual_hankel_microscopic_cp hT hz
  change qsiHankelActualEBClock=ENNReal.ofReal T at hc
  rw [hc]
  exact ⟨hforward.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hT).mpr hleft),
    ((ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ) < 3/10)).mpr hright).trans_le hreverse⟩

/-- Both directions are statements about the original actual maps and true source laws. -/
theorem qsi_hankel_both_operational_nonimplications :
    let a := qsiShellQQ qsiBenchmarkPhi
    let b := qsiShellQP qsiBenchmarkPhi qsiBenchmarkMomentum
    let c := qsiShellPP qsiBenchmarkMomentum
    let V := qsiStationaryFieldVariance (1/5) a b c
    qsiTrueDiscrepancy (1/5) 1 a b c V (1/10) 15 ≤ (1/1000:ℝ) ∧
      ¬ (qsiHankelImplemented (1/10) (by norm_num)).IsEntanglementBreaking ∧
      (qsiHankelImplemented (3/10) (by norm_num)).IsEntanglementBreaking ∧
      (1/1000:ℝ) < qsiTrueDiscrepancy (1/5) 10 a b c V (3/10) 15 :=
  ⟨qsi_hankel_stochastic_accuracy_at_tenth.1,
    (qsi_hankel_entanglement_to_tenth (1/10) (by norm_num) (le_refl _) 1 (by norm_num)).2.2,
    qsi_hankel_actual_eb_at_three_tenths,qsi_hankel_true_error_at_three_tenths⟩

/-- The EB-first probe uses the actual n=10 preparation, excitation 2 above 1/10. -/
theorem qsi_hankel_eb_first_energy_alignment :
    (∃ he : HasFiniteFockEnergy (qsiEnergyPreparedInput (1/5) (by norm_num) 10 (by norm_num)).operator,
      qsiPatchInputEnergy (1/5) (qsiEnergyPreparedInput (1/5) (by norm_num) 10 (by norm_num)) he -
        (1/10:ℝ)=2) ∧
      Real.log ‖(qsiHankelEnergyInput (3/10) (by norm_num)).sourceTMSVOutputPT 10 (by norm_num)‖=0 := by
  constructor
  · simpa only [show (10:ℝ)/5=2 by norm_num] using qsi_hankel_energy_preparation 10 (by norm_num)
  · exact qsi_hankel_energy_log_zero_at_three_tenths 10 (by norm_num)

end Mukanov.Bosonic

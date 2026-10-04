import Mukanov.Bosonic.QSIOriginalOutput
import Mukanov.QSI.HankelOpenRegions

/-! The original canonical Hankel benchmark feeds the constructed anisotropic
QSI map without a supplied diffusion, Wronskian, CP or output-moment premise.
Its certified slow stochastic accuracy coexists with actual entanglement
transmission. The converse EB-first result still needs Gaussian EB sufficiency. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder
namespace Mukanov.Bosonic
open FockTraceClass

/-- Original mu=1/5, sigma_c=1/10 amplitudes, not a replacement rational diffusion. -/
def qsiHankelImplemented (N : ℝ) (hN : 0 ≤ N) : FockChannel ℕ ℕ :=
  qsiImplementedChannel (1/5) N (qsiShellDiffusion qsiBenchmarkPhi qsiBenchmarkMomentum)
    (qsiShellDiffusion_isSymm qsiBenchmarkPhi qsiBenchmarkMomentum) hN qsi_actual_hankel_microscopic_cp

/-- Unrestricted complex trace-class action for the original special-function data. -/
theorem qsi_hankel_implemented_weyl (N : ℝ) (hN : 0 ≤ N) :
    ActualGaussianWeylLaw (qsiHankelImplemented N hN) (qsiXMatrix (1/5) N)
      (qsiNoise (1/5) N (qsiShellDiffusion qsiBenchmarkPhi qsiBenchmarkMomentum)) :=
  qsi_implemented_weyl _ _ _ _ _ _

/-- The original Hankel channel's same reference-compatible semigroup. -/
theorem qsi_hankel_implemented_semigroup (N h : ℝ) (hN : 0 ≤ N) (hh : 0 ≤ h) :
    qsiHankelImplemented (N+h) (add_nonneg hN hh) =
      (qsiHankelImplemented h hh).comp (qsiHankelImplemented N hN) :=
  qsi_implemented_semigroup _ _ _ _ _ _ _ _

@[simp] theorem qsi_hankel_implemented_zero :
    qsiHankelImplemented 0 (by norm_num) = FockChannel.identity ℕ :=
  qsi_implemented_zero _ _ _ _

/-- Same original finite-energy TMSV, with all output assumptions discharged. -/
theorem qsi_hankel_original_source_moments (N : ℝ) (hN : 0 ≤ N) (n : ℝ) (hn : 0 < n) :
    HasFiniteFockEnergy ((qsiHankelImplemented N hN).sourceTMSVOutput n hn).val ∧
      HasFockCovariance ((qsiHankelImplemented N hN).sourceTMSVOutput n hn).val 0
        (tmsvOutputCovariance
          (qsiPatchGaussianData (1/5) N (qsiShellDiffusion qsiBenchmarkPhi qsiBenchmarkMomentum)
            (qsiShellDiffusion_isSymm qsiBenchmarkPhi qsiBenchmarkMomentum)) n) :=
  qsi_original_source_moments _ _ _ _ _ _ n hn

/-- A proved positive rational margin at every time in the original initial interval. -/
theorem qsi_hankel_witness_to_tenth (N : ℝ) (hN : 0 ≤ N) (hNt : N ≤ 1/10) :
    (29/10:ℝ) ≤ gaussianWitness
      (qsiPatchGaussianData (1/5) N (qsiShellDiffusion qsiBenchmarkPhi qsiBenchmarkMomentum)
        (qsiShellDiffusion_isSymm qsiBenchmarkPhi qsiBenchmarkMomentum)) := by
  change (29/10:ℝ) ≤ gaussianWitness
    (qsiPatchGaussianData (1/5) N
      (qsiDiffusionMatrix (qsiShellQQ qsiBenchmarkPhi)
        (qsiShellQP qsiBenchmarkPhi qsiBenchmarkMomentum) (qsiShellPP qsiBenchmarkMomentum))
      (qsiDiffusionMatrix_isSymm _ _ _))
  rw [qsiEBWitness_eq]
  have hf := qsi_actual_hankel_fixed_time.forwardWitness
  by_cases he : N=1/10
  · simpa only [he] using hf
  · have hlt : N < 1/10 := lt_of_le_of_ne hNt he
    have h := qsiEBWitness_strictAntiOn (mu := (1/5:ℝ)) qsi_actual_hankel_microscopic_cp
      hN (show (0:ℝ) ≤ 1/10 by norm_num) hlt
    exact hf.trans h.le

/-- Actual positive PT trace norm and non-EB, at every finite positive source energy. -/
theorem qsi_hankel_entanglement_to_tenth (N : ℝ) (hN : 0 ≤ N) (hNt : N ≤ 1/10)
    (n : ℝ) (hn : 0 < n) :
    (¬ 0 ≤ ((qsiHankelImplemented N hN).sourceTMSVOutputPT n hn).val) ∧
      0 < Real.log ‖(qsiHankelImplemented N hN).sourceTMSVOutputPT n hn‖ ∧
      ¬ (qsiHankelImplemented N hN).IsEntanglementBreaking := by
  have hw : 0 < gaussianWitness
      (qsiPatchGaussianData (1/5) N (qsiShellDiffusion qsiBenchmarkPhi qsiBenchmarkMomentum)
        (qsiShellDiffusion_isSymm qsiBenchmarkPhi qsiBenchmarkMomentum)) :=
    lt_of_lt_of_le (by norm_num) (qsi_hankel_witness_to_tenth N hN hNt)
  exact ⟨qsi_original_source_npt _ _ _ _ _ _ n hn hw,
    qsi_original_source_log_positive _ _ _ _ _ _ n hn hw,
    qsi_original_not_eb_of_witness _ _ _ _ _ _ hw⟩

/-- True worst-input stochastic error, not merely a formal clock expression. -/
theorem qsi_hankel_stochastic_accuracy_at_tenth :
    let a := qsiShellQQ qsiBenchmarkPhi
    let b := qsiShellQP qsiBenchmarkPhi qsiBenchmarkMomentum
    let c := qsiShellPP qsiBenchmarkMomentum
    let V := qsiStationaryFieldVariance (1/5) a b c
    qsiTrueDiscrepancy (1/5) 1 a b c V (1/10) 15 ≤ (1/1000:ℝ) ∧
      qsiSourceAccuracyTime (1/5) 1 a b c V 15 (1/1000) ≤ ENNReal.ofReal (1/10:ℝ) := by
  have h := qsi_actual_hankel_fixed_time
  have hm : (0:ℝ) < 1/5 := by norm_num
  have hl : (1/5:ℝ) < 3/2 := by norm_num
  have hV := qsiStationaryFieldVariance_pos hm hl h.microscopicCP
  have hdec := qsiActualSlowUpperSq_antitone_of_decreasing hm hl hV h.decreasing
  have hM := hdec (show (1/10:ℝ) ≤ 15 by norm_num)
  exact qsi_stationary_accuracy_from_endpoints hm hl (by norm_num)
    (by constructor <;> norm_num) (by norm_num) h.microscopicCP
    (by linarith [h.forwardUpper]) (by linarith [h.forwardUpper,hM])

/-- An original-paper nonimplication with actual source functions and actual channel.
At N=1/10 the slow reduction is accurate and the same channel still transmits
entanglement at n=1. No unknown EB root is assumed to have been identified. -/
theorem qsi_hankel_accuracy_with_entanglement :
    let a := qsiShellQQ qsiBenchmarkPhi
    let b := qsiShellQP qsiBenchmarkPhi qsiBenchmarkMomentum
    let c := qsiShellPP qsiBenchmarkMomentum
    let V := qsiStationaryFieldVariance (1/5) a b c
    qsiTrueDiscrepancy (1/5) 1 a b c V (1/10) 15 ≤ (1/1000:ℝ) ∧
      qsiSourceAccuracyTime (1/5) 1 a b c V 15 (1/1000) ≤ ENNReal.ofReal (1/10:ℝ) ∧
      0 < Real.log ‖(qsiHankelImplemented (1/10) (by norm_num)).sourceTMSVOutputPT 1 (by norm_num)‖ ∧
      ¬ (qsiHankelImplemented (1/10) (by norm_num)).IsEntanglementBreaking := by
  have hacc := qsi_hankel_stochastic_accuracy_at_tenth
  have hent := qsi_hankel_entanglement_to_tenth (1/10) (by norm_num) (le_refl _) 1 (by norm_num)
  exact ⟨hacc.1,hacc.2,hent.2.1,hent.2.2⟩

end Mukanov.Bosonic

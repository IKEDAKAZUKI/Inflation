import Mukanov.Bosonic.HankelImplementedChannel
import Mukanov.Bosonic.QSIEnergyOutput

/-! The original benchmark's finite-energy diagnostic uses the same Hamiltonian
coordinates as its stochastic input class. The prepared channel is the raw QSI
map preceded by its fixed input-coordinate unitary. Only the raw map is asserted
to be a semigroup. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder
namespace Mukanov.Bosonic
open FockTraceClass

/-- Actual energy-normalized input followed by the original physical patch map. -/
def qsiHankelEnergyInput (N : ℝ) (hN : 0 ≤ N) : FockChannel ℕ ℕ :=
  qsiEnergyInputChannel (1/5) N (qsiShellDiffusion qsiBenchmarkPhi qsiBenchmarkMomentum)
    (qsiShellDiffusion_isSymm qsiBenchmarkPhi qsiBenchmarkMomentum) (by norm_num)
    hN qsi_actual_hankel_microscopic_cp

/-- Excitation n*mu is proved for the actual input state, not assigned to a raw TMSV. -/
theorem qsi_hankel_energy_preparation (n : ℝ) (hn : 0 < n) :
    ∃ he : HasFiniteFockEnergy (qsiEnergyPreparedInput (1/5) (by norm_num) n hn).operator,
      qsiPatchInputEnergy (1/5) (qsiEnergyPreparedInput (1/5) (by norm_num) n hn) he -
        (1/10:ℝ) = n/5 := by
  have hm : (0:ℝ) < 1/5 := by norm_num
  let he := (qsi_energy_prepared_input_moments (1/5) hm n hn).1
  refine ⟨he, ?_⟩
  have h := qsi_energy_prepared_input_excitation (1/5) hm n hn he
  simpa only [div_div, show (5:ℝ)*2=10 by norm_num, mul_one_div] using h

/-- Literal original raw map acting on the Hamiltonian-prepared input. -/
theorem qsi_hankel_energy_same_output (N : ℝ) (hN : 0 ≤ N) (n : ℝ) (hn : 0 < n) :
    (qsiHankelEnergyInput N hN).sourceTMSVOutput n hn =
      (qsiHankelImplemented N hN).tensor ℕ
        (ofDensity (qsiEnergyPreparedInput (1/5) (by norm_num) n hn)) := rfl

/-- The same finite-energy physical preparation has actual positive logarithmic PT norm. -/
theorem qsi_hankel_energy_log_to_tenth (N : ℝ) (hN : 0 ≤ N) (hNt : N ≤ 1/10)
    (n : ℝ) (hn : 0 < n) :
    0 < Real.log ‖(qsiHankelEnergyInput N hN).sourceTMSVOutputPT n hn‖ := by
  have hw : 0 < gaussianWitness
      (qsiPatchGaussianData (1/5) N (qsiShellDiffusion qsiBenchmarkPhi qsiBenchmarkMomentum)
        (qsiShellDiffusion_isSymm qsiBenchmarkPhi qsiBenchmarkMomentum)) :=
    lt_of_lt_of_le (by norm_num) (qsi_hankel_witness_to_tenth N hN hNt)
  exact qsi_energy_source_log_positive _ _ _ _ (by norm_num) _ _ n hn hw

/-- A source-level nonimplication with matching energy ratio n=1.
The stochastic window is [1/10,15] and the input excitation is exactly mu=1/5. -/
theorem qsi_hankel_energy_aligned_nonimplication :
    let a := qsiShellQQ qsiBenchmarkPhi
    let b := qsiShellQP qsiBenchmarkPhi qsiBenchmarkMomentum
    let c := qsiShellPP qsiBenchmarkMomentum
    let V := qsiStationaryFieldVariance (1/5) a b c
    qsiTrueDiscrepancy (1/5) 1 a b c V (1/10) 15 ≤ (1/1000:ℝ) ∧
      qsiSourceAccuracyTime (1/5) 1 a b c V 15 (1/1000) ≤ ENNReal.ofReal (1/10:ℝ) ∧
      (∃ he : HasFiniteFockEnergy (qsiEnergyPreparedInput (1/5) (by norm_num) 1 (by norm_num)).operator,
        qsiPatchInputEnergy (1/5) (qsiEnergyPreparedInput (1/5) (by norm_num) 1 (by norm_num)) he -
          (1/10:ℝ) = (1/5:ℝ)) ∧
      0 < Real.log ‖(qsiHankelEnergyInput (1/10) (by norm_num)).sourceTMSVOutputPT 1 (by norm_num)‖ ∧
      ¬ (qsiHankelImplemented (1/10) (by norm_num)).IsEntanglementBreaking := by
  have ha := qsi_hankel_stochastic_accuracy_at_tenth
  have he := qsi_hankel_energy_preparation 1 (by norm_num)
  have hp := qsi_hankel_energy_log_to_tenth (1/10) (by norm_num) (le_refl _) 1 (by norm_num)
  have hn := (qsi_hankel_entanglement_to_tenth (1/10) (by norm_num) (le_refl _) 1 (by norm_num)).2.2
  exact ⟨ha.1, ha.2, he, hp, hn⟩

end Mukanov.Bosonic

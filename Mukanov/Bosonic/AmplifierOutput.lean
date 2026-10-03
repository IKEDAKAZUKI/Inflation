import Mukanov.Bosonic.VacuumMomentDomain
import Mukanov.Bosonic.SqueezingGraph
import Mukanov.Bosonic.SpectralMomentEnergy
import Mukanov.Bosonic.CanonicalPPTWitness

/-! Premise-free output moments and entanglement of the original amplifier.
Only its physical squeezing range and the positive input energy are required. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace Mukanov.Bosonic
open Filter Topology InnerProductSpace
open scoped ComplexOrder ENNReal
open FockTraceClass

def amplifierGain (lam : ℝ) : ℝ := 1 / (1-lam^2)

lemma amplifier_gain_positive (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam < 1) :
    0 < amplifierGain lam := by
  unfold amplifierGain
  apply div_pos zero_lt_one
  nlinarith

lemma squeezing_scale_square_gain (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam < 1) :
    squeezingScale lam ^ 2 = amplifierGain lam := by
  rw [squeezingScale, inv_pow, Real.sq_sqrt (by nlinarith)]
  simp [amplifierGain, one_div]

lemma squeezing_noise_square_gain (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam < 1) :
    (squeezingScale lam * lam)^2 = amplifierGain lam - 1 := by
  have h : squeezingScale lam ^ 2 * (1-lam^2) = 1 := by
    exact_mod_cast squeezing_scale_identity lam h0 h1
  rw [mul_pow, ← squeezing_scale_square_gain lam h0 h1]
  nlinarith

def amplifierGaussianData (lam : ℝ) : OneModeGaussianData where
  X := fun i j => if i=j then squeezingScale lam else 0
  Y := fun i j => if i=j then (squeezingScale lam * lam)^2/2 else 0
  y_symm := by ext i j; simp [Matrix.transpose_apply, eq_comm]

lemma amplifier_prepared_covariance (lam n : ℝ) :
    preparedSourceCovariance (squeezingSymplectic lam)
      (fun i j => if i=j then 1/2 else 0) n =
        tmsvOutputCovariance (amplifierGaussianData lam) n := by
  funext i j
  rcases i with ⟨i,a⟩
  rcases j with ⟨j,b⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
    simp [preparedSourceCovariance, squeezingSymplectic, amplifierGaussianData,
      tmsvOutputCovariance, tmsvCovariance, tmsvV, tmsvC, fromBlocks, tmsvZ,
      Mat2.ofEntries, Matrix.mul_apply, Matrix.transpose_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two] <;> ring

/-- The same existing amplifier output acquires its original source covariance. -/
theorem vacuum_amplifier_source_moments (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam < 1)
    (n : ℝ) (hn : 0 < n) :
    HasFiniteFockEnergy ((vacuumAmplifier lam h0 h1).sourceTMSVOutput n hn).val ∧
      HasFockCovariance ((vacuumAmplifier lam h0 h1).sourceTMSVOutput n hn).val
        (fun _ => 0) (tmsvOutputCovariance (amplifierGaussianData lam) n) := by
  have h := prepared_source_covariance_from_weyl (twoModeSqueezing lam h0 h1)
    (squeezingSymplectic lam) (squeezing_joint_weyl_law lam h0 h1)
    numberVacuumDensity number_vacuum_one_mode_energy n hn
  have hc : densityPreparedChannel (twoModeSqueezing lam h0 h1) numberVacuumDensity =
      vacuumAmplifier lam h0 h1 := rfl
  have hm : preparedSourceMean (squeezingSymplectic lam)
      (oneModeMean numberVacuumDensity number_vacuum_one_mode_energy) = fun _ => 0 := by
    funext i
    simp [preparedSourceMean, number_vacuum_mean]
  have hv : oneModeCovariance numberVacuumDensity number_vacuum_one_mode_energy =
      fun i j => if i=j then 1/2 else 0 := by
    funext i j
    exact number_vacuum_covariance i j
  rw [hc, hm, hv, amplifier_prepared_covariance] at h
  exact h

lemma amplifier_witness (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam < 1) :
    gaussianWitness (amplifierGaussianData lam) = 4 * amplifierGain lam := by
  simp only [gaussianWitness, amplifierGaussianData, OneModeGaussianData.tau, Mat2.det,
    Matrix.det_fin_two, ite_true, show (0 : Fin 2) ≠ 1 by decide,
    show (1 : Fin 2) ≠ 0 by decide, if_false, mul_zero, sub_zero]
  rw [← pow_two, squeezing_scale_square_gain lam h0 h1, squeezing_noise_square_gain lam h0 h1]
  ring

def amplifierSourceCovariance (lam n : ℝ) (i j : TwoModeQuadratureIndex) : ℝ :=
  if i.1 = j.1 then
    if i.2 = j.2 then (if i.1=0 then amplifierGain lam * (n+1) - 1/2 else n+1/2) else 0
  else if i.2=j.2 then
    squeezingScale lam * Real.sqrt (n*(n+1)) * (if i.2=0 then 1 else -1)
  else 0

lemma amplifier_covariance_entries (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam < 1) (n : ℝ) :
    tmsvOutputCovariance (amplifierGaussianData lam) n = amplifierSourceCovariance lam n := by
  rw [← amplifier_prepared_covariance]
  funext i j
  rcases i with ⟨i,a⟩
  rcases j with ⟨j,b⟩
  have hg := squeezing_scale_square_gain lam h0 h1
  have hs := squeezing_noise_square_gain lam h0 h1
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
    simp [preparedSourceCovariance, squeezingSymplectic, amplifierSourceCovariance,
      Fin.sum_univ_two] <;>
    nlinarith [hg, hs, congrArg (fun t : ℝ => n*t) hg]

/-- Exact positive spectral energy, including lambda=0. -/
theorem vacuum_amplifier_source_energy (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam < 1)
    (n : ℝ) (hn : 0 < n) :
    HasSum (fun p => fockEnergyWeight p *
      fockDiagonal ((vacuumAmplifier lam h0 h1).sourceTMSVOutput n hn).val p)
      ((amplifierGain lam + 1) * n + amplifierGain lam) := by
  let C := vacuumAmplifier lam h0 h1
  let out := C.sourceTMSVOutput n hn
  have hd := (C.source_tmsv_output_pt_domain n hn).1
  let rho : FockDensity (ℕ × ℕ) := ⟨out.val,out.property,hd.1,hd.2⟩
  have hV := (vacuum_amplifier_source_moments lam h0 h1 n hn).2
  have h := spectral_energy_of_covariance rho (fun _ => 0)
    (tmsvOutputCovariance (amplifierGaussianData lam) n) hV
  rw [amplifier_covariance_entries lam h0 h1 n] at h
  convert! h using 1
  simp [amplifierSourceCovariance, Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

/-- The actual trace-class PT of the same source output fails positivity. -/
theorem vacuum_amplifier_source_npt (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam < 1)
    (n : ℝ) (hn : 0 < n) :
    ¬ 0 ≤ ((vacuumAmplifier lam h0 h1).sourceTMSVOutputPT n hn).val := by
  let C := vacuumAmplifier lam h0 h1
  let out := C.sourceTMSVOutput n hn
  have hd := C.source_tmsv_output_pt_domain n hn
  let rho : FockDensity (ℕ × ℕ) := ⟨out.val,out.property,hd.1.1,hd.1.2⟩
  obtain ⟨he,hV⟩ := vacuum_amplifier_source_moments lam h0 h1 n hn
  apply actual_existing_pt_npt_of_witness rho he (amplifierGaussianData lam) hn hV
    (C.sourceTMSVOutputPT n hn).val hd.2.1
  rw [amplifier_witness lam h0 h1]
  exact mul_pos (by norm_num) (amplifier_gain_positive lam h0 h1)

/-- Strict positivity is for the actual logarithmic PT norm of the same output. -/
theorem vacuum_amplifier_source_log_positive (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam < 1)
    (n : ℝ) (hn : 0 < n) :
    0 < Real.log ‖(vacuumAmplifier lam h0 h1).sourceTMSVOutputPT n hn‖ := by
  have h := (vacuumAmplifier lam h0 h1).source_tmsv_output_log_zero_iff n hn
  have hnpt := vacuum_amplifier_source_npt lam h0 h1 n hn
  rw [FockChannel.source_tmsv_output_canonical_pt] at h
  exact lt_of_le_of_ne h.1 (Ne.symm (fun hz => hnpt (h.2.mp hz)))

/-- The original amplifier preserves finite-energy entanglement transmission. -/
theorem vacuum_amplifier_not_eb (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam < 1) :
    ¬ (vacuumAmplifier lam h0 h1).IsEntanglementBreaking := by
  intro h
  have hz := (vacuumAmplifier lam h0 h1).eb_source_tmsv_log_zero h 1 (by norm_num)
  have hp := vacuum_amplifier_source_log_positive lam h0 h1 1 (by norm_num)
  linarith

end Mukanov.Bosonic

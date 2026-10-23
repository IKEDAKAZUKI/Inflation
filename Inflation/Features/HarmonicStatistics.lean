import Inflation.Features.Envelope

/-! Mean, phase, extrema and logarithmic periodicity of the exact feature envelope. -/
noncomputable section
set_option autoImplicit false
namespace Inflation.Features
open MeasureTheory

theorem rowSq_euclidean (u : EuclideanSpace ℝ (Fin 2)) : rowSq u=‖u‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  exact rowSq_eq_sum u

/-- A phase representation with the amplitude from equation (70), including zero amplitude. -/
theorem envelope_phase (u v : Row) (hD : 0<rowTotal u v) :
    ∃ psi : ℝ,∀ theta : ℝ,
      envelope u v theta=1/2+envelopeAmplitude u v*Real.cos (2*theta+psi) := by
  let z : ℂ := ⟨(rowSq u-rowSq v)/2,-rowDot u v⟩
  have hn : ‖z‖=Real.sqrt (amplitudeRadicand u v) := by
    rw [Complex.norm_def]
    congr 1
    dsimp [z,Complex.normSq,amplitudeRadicand]
    ring
  have hc : Real.sqrt (amplitudeRadicand u v)*Real.cos z.arg=(rowSq u-rowSq v)/2 := by
    simpa only [hn] using Complex.norm_mul_cos_arg z
  have hs : Real.sqrt (amplitudeRadicand u v)*Real.sin z.arg= -rowDot u v := by
    simpa only [hn] using Complex.norm_mul_sin_arg z
  refine ⟨z.arg,?_⟩
  intro theta
  rw [envelope_harmonic u v hD,Real.cos_add]
  unfold envelopeAmplitude
  field_simp [hD.ne']
  nlinarith [congrArg (fun t : ℝ => t*Real.cos (2*theta)) hc,
    congrArg (fun t : ℝ => t*Real.sin (2*theta)) hs]

/-- The amplitude is attained in both directions and bounds the whole phase orbit. -/
theorem envelope_extrema (u v : Row) (hD : 0<rowTotal u v) :
    (∀ theta,|envelope u v theta-1/2|≤envelopeAmplitude u v) ∧
    (∃ theta, envelope u v theta=1/2+envelopeAmplitude u v) ∧
    (∃ theta, envelope u v theta=1/2-envelopeAmplitude u v) := by
  obtain ⟨psi,hpsi⟩ := envelope_phase u v hD
  have hA := (amplitude_bounds u v hD).1
  refine ⟨?_,?_,?_⟩
  · intro theta
    rw [hpsi]
    simp only [add_sub_cancel_left,abs_mul,abs_of_nonneg hA]
    exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) hA).trans_eq (mul_one _)
  · refine ⟨-psi/2,?_⟩
    rw [hpsi,show 2*(-psi/2)+psi=0 by ring,Real.cos_zero,mul_one]
  · refine ⟨(Real.pi-psi)/2,?_⟩
    rw [hpsi,show 2*((Real.pi-psi)/2)+psi=Real.pi by ring,Real.cos_pi]
    ring

/-- The exact period mean in equation (69) is one half. -/
theorem envelope_period_mean (u v : Row) (hD : 0<rowTotal u v) :
    (∫ theta in (0:ℝ)..Real.pi,envelope u v theta)/Real.pi=1/2 := by
  have hc : (∫ t in (0:ℝ)..Real.pi,Real.cos (2*t))=0 := by
    rw [intervalIntegral.integral_comp_mul_left _ (by norm_num : (2:ℝ) ≠ 0)]
    simp [integral_cos,Real.sin_two_mul]
  have hs : (∫ t in (0:ℝ)..Real.pi,Real.sin (2*t))=0 := by
    rw [intervalIntegral.integral_comp_mul_left _ (by norm_num : (2:ℝ) ≠ 0)]
    norm_num [integral_sin,Real.cos_two_mul]
  have hcos : IntervalIntegrable (fun t : ℝ => Real.cos (2*t)) volume 0 Real.pi := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hsin : IntervalIntegrable (fun t : ℝ => Real.sin (2*t)) volume 0 Real.pi := by
    apply Continuous.intervalIntegrable
    fun_prop
  simp_rw [envelope_harmonic u v hD]
  rw [intervalIntegral.integral_add
      (intervalIntegrable_const.add (hcos.const_mul _)) (hsin.const_mul _),
    intervalIntegral.integral_add intervalIntegrable_const (hcos.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,hc,hs]
  simp [Real.pi_ne_zero]
  <;> field_simp [Real.pi_ne_zero]
  <;> ring

/-- The exact limiting version of the harmonic form used in the numerical fit (69). -/
theorem logarithmic_harmonic_form (u v : Row) (hD : 0<rowTotal u v) (r : ℝ) :
    ∃ psi : ℝ,∀ x : ℝ,
      envelope u v (r*Real.log x/2)=1/2+
        envelopeAmplitude u v*Real.cos (r*Real.log x+psi) := by
  obtain ⟨psi,h⟩ := envelope_phase u v hD
  refine ⟨psi,fun x => ?_⟩
  have ha : 2*(r*Real.log x/2)+psi=r*Real.log x+psi := by ring
  simpa only [ha] using h (r*Real.log x/2)

/-- Positive logarithmic period 2*pi/|r|, with either sign of the coupling. -/
theorem logarithmic_periodicity (u v : Row) (r : ℝ) (hr : r ≠ 0) (x : ℝ) (hx : 0<x) :
    envelope u v (r*Real.log (x*Real.exp (2*Real.pi/|r|))/2)=
      envelope u v (r*Real.log x/2) := by
  rw [Real.log_mul hx.ne' (Real.exp_pos _).ne',Real.log_exp]
  rcases lt_or_gt_of_ne hr with hn|hp
  · rw [abs_of_neg hn]
    have ha : r*(Real.log x+2*Real.pi/(-r))/2=r*Real.log x/2-Real.pi := by
      field_simp [hr]
      <;> ring
    rw [ha]
    have h := envelope_pi_periodic u v (r*Real.log x/2-Real.pi)
    simpa only [sub_add_cancel] using h.symm
  · rw [abs_of_pos hp]
    have ha : r*(Real.log x+2*Real.pi/r)/2=r*Real.log x/2+Real.pi := by
      field_simp [hr]
      <;> ring
    rw [ha]
    exact envelope_pi_periodic u v _

end Inflation.Features

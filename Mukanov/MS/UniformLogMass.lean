import Mukanov.MS.UniformParameterBounds

/-! The explicit logarithmic finite-interval coefficient envelope in review
v15. Integrability and set/interval integral conversion are proved as well. -/
namespace Mukanov
open Set MeasureTheory
open scoped Matrix.Norms.L2Operator

noncomputable def msLogMass (R B l b : ℝ) : ℝ :=
  (b-l)+(1+R)*Real.log (b/l)+B*(1/l-1/b)

lemma ms_raw_envelope_primitive (R B : ℝ) {t : ℝ} (ht : 0<t) :
    HasDerivAt (fun u=>u+(1+R)*Real.log u-B/u) (msRawEnvelope R B t) t := by
  have h := ((hasDerivAt_id t).add ((Real.hasDerivAt_log ht.ne').const_mul (1+R))).sub
    ((hasDerivAt_const t B).div (hasDerivAt_id t) ht.ne')
  convert! h using 1 <;> simp only [msRawEnvelope,id_eq]
  field_simp
  ring

/-- The actual finite set integral of the envelope equals the logarithmic
mass; an antiderivative alone is not substituted for integrability. -/
theorem ms_raw_envelope_integral {R B l b : ℝ} (hl : 0<l) (hlb : l≤b) :
    (∫ t in Icc l b,msRawEnvelope R B t)=msLogMass R B l b := by
  have hb : 0<b := hl.trans_le hlb
  have hsub : uIcc l b⊆Ioi (0:ℝ) := by
    rw [uIcc_of_le hlb]
    exact fun t ht=>hl.trans_le ht.1
  have hi := ((ms_raw_envelope_continuous R B).mono hsub).intervalIntegrable (μ:=volume)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht=>ms_raw_envelope_primitive R B (hsub ht)) hi
  rw [intervalIntegral.integral_of_le hlb,← integral_Icc_eq_integral_Ioc] at he
  rw [he]
  unfold msLogMass
  rw [Real.log_div hb.ne' hl.ne']
  ring

lemma ms_log_mass_nonneg {R B l b : ℝ} (hR : 0≤R) (hB : 0≤B) (hl : 0<l) (hlb : l≤b) :
    0≤ msLogMass R B l b := by
  rw [← ms_raw_envelope_integral hl hlb]
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have ht0 : 0<t := hl.trans_le ht.1
  unfold msRawEnvelope
  positivity

/-- Parameter-independent integral of the norm of the literal MS generator.
This is the common finite-mass premise, with its proposed explicit formula. -/
theorem ms_raw_uniform_log_mass {r m2 R B l b : ℝ}
    (hR : 0≤R) (hB : 0≤B) (hr : |r|≤R) (hm : |m2|≤B) (hl : 0<l) (hlb : l≤b) :
    (∫ t in Icc l b,‖msGenerator t r m2‖)≤ msLogMass R B l b := by
  have hsub : Icc l b⊆Ioi (0:ℝ) := fun t ht=>hl.trans_le ht.1
  have hi : IntegrableOn (fun t=>‖msGenerator t r m2‖) (Icc l b) :=
    ((ms_parameter_generator_continuous r m2).mono hsub).norm.integrableOn_compact isCompact_Icc
  have he : IntegrableOn (msRawEnvelope R B) (Icc l b) :=
    ((ms_raw_envelope_continuous R B).mono hsub).integrableOn_compact isCompact_Icc
  rw [← ms_raw_envelope_integral hl hlb]
  apply integral_mono_ae hi he
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact ms_raw_uniform_norm hR hB hr hm (hl.trans_le ht.1)

end Mukanov

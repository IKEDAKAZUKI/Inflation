import Inflation.MukhanovSasaki.UVInstance

namespace Inflation
open Filter Topology Set MeasureTheory
open scoped Matrix.Norms.L2Operator

lemma inverse_square_envelope_integrable (C : ℝ) {X : ℝ} (hX : 0 < X) :
    IntegrableOn (fun u : ℝ => C/u^2) (Ioi X) := by
  have he : (fun u : ℝ => C/u^2) = (fun u : ℝ => C*(1/u^2)) := by
    funext u; ring
  rw [he]
  exact (inverse_square_integrable hX).const_mul C

lemma inverse_square_envelope_integral (C : ℝ) {X : ℝ} (hX : 0 < X) :
    (∫ u in Ici X, C/u^2) = C/X := by
  rw [integral_Ici_eq_integral_Ioi]
  have he : (fun u : ℝ => C/u^2) = (fun u : ℝ => C*(1/u^2)) := by
    funext u; ring
  rw [he, integral_const_mul, inverse_square_integral hX]
  ring

lemma msRemainder_continuous (m2 xStar : ℝ) :
    ContinuousOn (msInteractionRemainder m2 xStar) (Ioi 0) := by
  intro x hx
  have hne : x ≠ 0 := ne_of_gt hx
  have hsq : x^2 ≠ 0 := pow_ne_zero 2 hne
  have hc : ContinuousAt (msInteractionRemainder m2 xStar) x := by
    unfold msInteractionRemainder freeRotation4
    fun_prop
  exact hc.continuousWithinAt

lemma matrix_inverse_square_integrable {H : ℝ → Mat4} {C X : ℝ}
    (hc : ContinuousOn H (Ioi 0)) (hX : 0 < X)
    (hb : ∀ u > 0, ‖H u‖ ≤ C/u^2) : IntegrableOn H (Ici X) := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  apply (inverse_square_envelope_integrable C hX).mono'
    ((hc.mono (Ioi_subset_Ioi hX.le)).aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  exact hb u (hX.trans hu)

lemma matrix_inverse_square_tail {H : ℝ → Mat4} {C X : ℝ}
    (hc : ContinuousOn H (Ioi 0)) (hX : 0 < X)
    (hb : ∀ u > 0, ‖H u‖ ≤ C/u^2) :
    (∫ u in Ici X, ‖H u‖) ≤ C/X := by
  rw [← inverse_square_envelope_integral C hX]
  apply integral_mono_ae (matrix_inverse_square_integrable hc hX hb).norm
    ((integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr (inverse_square_envelope_integrable C hX))
  filter_upwards [ae_restrict_mem measurableSet_Ici] with u hu
  exact hb u (hX.trans_le hu)

lemma msUV_oscillation_continuous (r m2 ell : ℝ) {xStar : ℝ} (hs : 0 < xStar) :
    ContinuousOn (msUVData r m2 xStar ell).KoscRot (Ioi 0) := by
  apply (msDressedOscillation_continuous r hs).congr
  intro x hx
  exact msUVData_oscillation r m2 ell hs hx

lemma positive_continuous_locally_integrable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {H : ℝ → E} {ell : ℝ} (hc : ContinuousOn H (Ioi 0)) (he : 0 < ell) :
    LocallyIntervalIntegrableOnIci H ell := by
  intro u hu v hv
  apply ContinuousOn.intervalIntegrable
  apply hc.mono
  intro t ht
  exact lt_of_lt_of_le (lt_min (he.trans_le hu) (he.trans_le hv)) ht.1

lemma msUV_kernel_sum_bound (r m2 xStar : ℝ) {ell x : ℝ}
    (he : 0 < ell) (hx : ell ≤ x) :
    ‖(msUVData r m2 xStar ell).KoscRot x‖ +
      ‖(msUVData r m2 xStar ell).KremRot x‖ ≤ msMultiplierConstant r m2 ell/x := by
  have hp : 0 < x := he.trans_le hx
  have hko : ‖(msUVData r m2 xStar ell).KoscRot x‖ ≤ 2*msFastConstant r/x := by
    apply (rotateKernel_opNorm_le _ _).trans
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hp)]
    exact (mul_le_mul_of_nonneg_left (msOscillatoryKernel_bound r (x-xStar))
      (one_div_nonneg.mpr hp.le)).trans_eq (by ring)
  have hkr : ‖(msUVData r m2 xStar ell).KremRot x‖ ≤ msRemainderConstant m2/x^2 :=
    (rotateKernel_opNorm_le _ _).trans (msInteractionRemainder_bound m2 xStar x)
  have hdiv : msRemainderConstant m2/x ≤ msRemainderConstant m2/ell :=
    div_le_div_of_nonneg_left (norm_nonneg _) he hx
  have hdiv2 := div_le_div_of_nonneg_right hdiv hp.le
  have hid : msRemainderConstant m2/x/x = msRemainderConstant m2/x^2 := by ring
  rw [hid] at hdiv2
  unfold msMultiplierConstant
  rw [add_div]
  exact add_le_add hko (hkr.trans hdiv2)

/-- Every UV field is discharged from the concrete constant-coupling MS data.
The envelopes majorize the actual tails; no UV hypothesis is supplied as input. -/
theorem msUV_hypotheses {r m2 xStar ell : ℝ}
    (hr : r ≠ 0) (he : 0 < ell) (hstar : ell ≤ xStar) :
    UVHypotheses (msUVData r m2 xStar ell) ell (msMultiplierConstant r m2 ell) := by
  have hs : 0 < xStar := he.trans_le hstar
  have hCP := msPrimitiveConstant_nonneg r
  have hCR : 0 ≤ msRemainderConstant m2 := norm_nonneg _
  have hCK := msMultiplierConstant_nonneg r m2 he
  have htheta : ContinuousOn (fun u : ℝ => r/u) (Ioi 0) := by
    apply continuousOn_const.div continuousOn_id
    intro u hu
    exact ne_of_gt hu
  refine {
    xMin_pos := he
    cK_nonneg := hCK
    rInf_ne_zero := hr
    xStar_mem := hstar
    turnLocallyIntegrable := positive_continuous_locally_integrable htheta he
    oscillatoryLocallyIntegrable := positive_continuous_locally_integrable
      (msUV_oscillation_continuous r m2 ell hs) he
    r_tends := tendsto_const_nhds
    decomposition := ?_
    epsOsc_nonneg := ?_
    epsRem_nonneg := ?_
    epsTurn_nonneg := by intro x hx; exact le_rfl
    epsOsc_tends := inverse_envelope_tendsto _
    epsRem_tends := inverse_envelope_tendsto _
    epsTurn_tends := tendsto_const_nhds
    epsOsc_antitone := inverse_envelope_antitone hCP he
    epsRem_antitone := inverse_envelope_antitone hCR he
    epsTurn_antitone := by intro u hu v hv huv; exact le_rfl
    oscillatoryPrimitiveExists := ?_
    oscillatoryPrimitiveBound := ?_
    remIntegrable := matrix_inverse_square_integrable (msRemainder_continuous m2 xStar)
      he (fun u hu => msInteractionRemainder_bound m2 xStar u)
    remTailBound := ?_
    turnIntegrable := by simp [msUVData]
    turnTail := by intro x hx; simp [msUVData]
    multiplierEnvelope := ?_
    multiplierNonneg := ?_
    multiplierIntegrable := (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr
      (inverse_square_envelope_integrable _ he)
    multiplierTail := ?_
  }
  · intro x hx
    exact ms_interaction_generator_exact (ne_of_gt (he.trans_le hx)) r m2 xStar
  · intro x hx
    exact div_nonneg hCP (he.le.trans hx)
  · intro x hx
    exact div_nonneg hCR (he.le.trans hx)
  · intro x hx
    exact (msUVData_primitive r m2 ell hs (he.trans_le hx)).1
  · intro x hx
    exact (msUVData_primitive r m2 ell hs (he.trans_le hx)).2.2
  · intro x hx
    exact matrix_inverse_square_tail (msRemainder_continuous m2 xStar)
      (he.trans_le hx) (fun u hu => msInteractionRemainder_bound m2 xStar u)
  · intro x hx
    have hP := (msUVData_primitive r m2 ell hs (he.trans_le hx)).2.2
    have hsum := msUV_kernel_sum_bound r m2 xStar he hx
    exact (mul_le_mul hP hsum (by positivity)
      (div_nonneg hCP (he.le.trans hx))).trans_eq (by change _ = msPrimitiveConstant r * msMultiplierConstant r m2 ell/x^2; ring)
  · intro x hx
    exact div_nonneg (mul_nonneg hCP hCK) (sq_nonneg x)
  · intro x hx
    change (∫ u in Ici x, msPrimitiveConstant r * msMultiplierConstant r m2 ell/u^2) ≤
      msMultiplierConstant r m2 ell * (msPrimitiveConstant r/x + msRemainderConstant m2/x)
    rw [inverse_square_envelope_integral _ (he.trans_le hx)]
    have hn := mul_nonneg hCK (div_nonneg hCR (he.le.trans hx))
    calc
      msPrimitiveConstant r * msMultiplierConstant r m2 ell / x =
          msMultiplierConstant r m2 ell * (msPrimitiveConstant r/x) := by ring
      _ ≤ _ := by nlinarith only [hn]

end Inflation

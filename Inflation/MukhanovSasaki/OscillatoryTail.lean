import Inflation.MukhanovSasaki.OscillatoryPrimitive

namespace Inflation
open Filter Topology Set MeasureTheory
open scoped Matrix.Norms.L2Operator

lemma msFastConstant_nonneg (r : ℝ) : 0 ≤ msFastConstant r := by
  unfold msFastConstant
  positivity

lemma msDressedOscillation_continuous (r : ℝ) {xStar : ℝ} (hs : 0 < xStar) :
    ContinuousOn (msDressedOscillation r xStar) (Ioi 0) := by
  intro x hx
  have hphase := (msConstantPhase_derivative r hs hx).continuousAt
  have hne : x ≠ 0 := ne_of_gt hx
  have hsq : x^2 ≠ 0 := pow_ne_zero 2 hne
  have h2sq : (2:ℝ)*x^2 ≠ 0 := mul_ne_zero (by norm_num) hsq
  have hc : ContinuousAt (msDressedOscillation r xStar) x := by
    unfold msDressedOscillation rotateKernel
    simp only [bsRotation4_scalar_form, msOscillatoryKernel_scalar]
    fun_prop
  exact hc.continuousWithinAt

lemma msDifferentiatedRemainder_continuous (r : ℝ) {xStar : ℝ} (hs : 0 < xStar) :
    ContinuousOn (msDifferentiatedRemainder r xStar) (Ioi 0) := by
  intro x hx
  have hphase := (msConstantPhase_derivative r hs hx).continuousAt
  have hne : x ≠ 0 := ne_of_gt hx
  have hsq : x^2 ≠ 0 := pow_ne_zero 2 hne
  have h2sq : (2:ℝ)*x^2 ≠ 0 := mul_ne_zero (by norm_num) hsq
  have hc : ContinuousAt (msDifferentiatedRemainder r xStar) x := by
    unfold msDifferentiatedRemainder msRotatedFast rotateKernel msFastPrimitive
    simp only [bsRotation4_scalar_form]
    fun_prop
  exact hc.continuousWithinAt

lemma msBoundaryTerm_tendsto (r xStar : ℝ) :
    Tendsto (msBoundaryTerm r xStar) atTop (𝓝 (0 : Mat4)) := by
  have ht : Tendsto (fun x : ℝ => msFastConstant r / x) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      (tendsto_const_nhds.mul tendsto_inv_atTop_zero :
        Tendsto (fun x : ℝ => msFastConstant r * x⁻¹) atTop (𝓝 (msFastConstant r * 0)))
  apply squeeze_zero_norm' _ ht
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  exact msBoundaryTerm_bound r xStar hx

lemma msDifferentiatedRemainder_integrable (r : ℝ) {xStar X : ℝ}
    (hs : 0 < xStar) (hX : 0 < X) :
    IntegrableOn (msDifferentiatedRemainder r xStar) (Ioi X) := by
  have hc := (msDifferentiatedRemainder_continuous r hs).mono
    (Ioi_subset_Ioi hX.le)
  have hi : IntegrableOn (fun x : ℝ => msFastConstant r * (1 + |r|) / x^2) (Ioi X) := by
    change Integrable (fun x : ℝ => msFastConstant r * (1 + |r|) / x^2) (volume.restrict (Ioi X))
    simpa only [div_eq_mul_inv, one_div, one_mul] using
      (inverse_square_integrable hX).const_mul (msFastConstant r * (1 + |r|))
  apply hi.mono' (hc.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact msDifferentiatedRemainder_bound r xStar (hX.trans hx)

/-- The actual oscillatory integral exists conditionally, with the canonical
selector and the sign fixed by differentiation of its fast primitive. -/
theorem ms_oscillatory_tail (r : ℝ) {xStar X : ℝ} (hs : 0 < xStar) (hX : 0 < X) :
    ImproperIntegrableAtTop (msDressedOscillation r xStar) X ∧
    improperIntegralAtTop (msDressedOscillation r xStar) X =
      -msBoundaryTerm r xStar X - ∫ u in Ioi X, msDifferentiatedRemainder r xStar u ∧
    ‖improperIntegralAtTop (msDressedOscillation r xStar) X‖ ≤
      msFastConstant r * (2 + |r|) / X := by
  have hi := msDifferentiatedRemainder_integrable r hs hX
  have hp := conditional_tail_from_primitive hX
    (msDressedOscillation_continuous r hs) (msDifferentiatedRemainder_continuous r hs)
    (fun u hu => msBoundaryTerm_derivative r hs hu) (msBoundaryTerm_tendsto r xStar) hi
  have hb := conditional_tail_bound hX
    (msDressedOscillation_continuous r hs) (msDifferentiatedRemainder_continuous r hs)
    (fun u hu => msBoundaryTerm_derivative r hs hu) (msBoundaryTerm_tendsto r xStar) hi
    (msBoundaryTerm_bound r xStar hX)
    (fun u hu => msDifferentiatedRemainder_bound r xStar (hX.trans hu))
  refine ⟨hb.1, improperIntegralAtTop_eq hp, ?_⟩
  convert hb.2 using 1 <;> ring

end Inflation

import Inflation.MukhanovSasaki.OscillatoryTail

namespace Inflation
open Filter Topology Set MeasureTheory
open scoped Matrix.Norms.L2Operator

noncomputable def msPrimitiveConstant (r : ℝ) : ℝ := msFastConstant r * (2 + |r|)
noncomputable def msRemainderConstant (m2 : ℝ) : ℝ := ‖massMSGenerator m2‖
noncomputable def msMultiplierConstant (r m2 ell : ℝ) : ℝ :=
  2 * msFastConstant r + msRemainderConstant m2 / ell

/-- Explicit data from the actual MS parameters. The error functions are
majorants; they are not asserted to equal supremum-defined manuscript tails. -/
noncomputable def msUVData (r m2 xStar ell : ℝ) : UVKernelData where
  r := fun _ => r
  rInf := r
  Kosc := fun x => msOscillatoryKernel r (x - xStar)
  Krem := msInteractionRemainder m2 xStar
  Gtilde := msInteractionGenerator r m2 xStar
  xStar := xStar
  gK := fun x => msPrimitiveConstant r * msMultiplierConstant r m2 ell / x^2
  epsOsc := fun x => msPrimitiveConstant r / x
  epsRem := fun x => msRemainderConstant m2 / x
  epsTurn := fun _ => 0

lemma msPrimitiveConstant_nonneg (r : ℝ) : 0 ≤ msPrimitiveConstant r := by
  unfold msPrimitiveConstant
  exact mul_nonneg (msFastConstant_nonneg r) (by positivity)

lemma msMultiplierConstant_nonneg (r m2 : ℝ) {ell : ℝ} (he : 0 < ell) :
    0 ≤ msMultiplierConstant r m2 ell := by
  unfold msMultiplierConstant msRemainderConstant
  exact add_nonneg (mul_nonneg (by norm_num) (msFastConstant_nonneg r)) (by positivity)

/-- The actual theta integral, not a separately selectable logarithmic phase. -/
theorem msUVData_theta (r m2 ell : ℝ) {xStar x : ℝ} (hs : 0 < xStar) (hx : 0 < x) :
    (msUVData r m2 xStar ell).theta x = msConstantPhase r xStar x := by
  unfold UVKernelData.theta msUVData msConstantPhase
  simp only [div_eq_mul_inv, intervalIntegral.integral_const_mul, integral_inv_of_pos hs hx]
  ring

lemma msUVData_oscillation (r m2 ell : ℝ) {xStar x : ℝ} (hs : 0 < xStar) (hx : 0 < x) :
    (msUVData r m2 xStar ell).KoscRot x = msDressedOscillation r xStar x := by
  unfold UVKernelData.KoscRot
  rw [msUVData_theta r m2 ell hs hx]
  rfl

/-- Transfer a conditional tail only on its valid positive half-line. -/
theorem msUVData_primitive (r m2 ell : ℝ) {xStar X : ℝ} (hs : 0 < xStar) (hX : 0 < X) :
    ImproperIntegrableAtTop (msUVData r m2 xStar ell).KoscRot X ∧
    (msUVData r m2 xStar ell).P X =
      -msBoundaryTerm r xStar X - ∫ u in Ioi X, msDifferentiatedRemainder r xStar u ∧
    ‖(msUVData r m2 xStar ell).P X‖ ≤ msPrimitiveConstant r / X := by
  obtain ⟨hi,he,hb⟩ := ms_oscillatory_tail r hs hX
  have hp := hasImproperIntegralAtTop_improperIntegralAtTop hi
  have hh : HasImproperIntegralAtTop (msUVData r m2 xStar ell).KoscRot X
      (improperIntegralAtTop (msDressedOscillation r xStar) X) := by
    apply hp.congr'
    filter_upwards [eventually_ge_atTop X] with R hR
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hR] at hu
    exact (msUVData_oscillation r m2 ell hs (hX.trans_le hu.1)).symm
  have hid := improperIntegralAtTop_eq hh
  refine ⟨⟨_,hh⟩, ?_, ?_⟩
  · exact hid.trans he
  · change ‖improperIntegralAtTop (msUVData r m2 xStar ell).KoscRot X‖ ≤ _
    rw [hid]
    exact hb

lemma inverse_envelope_tendsto (C : ℝ) :
    Tendsto (fun x : ℝ => C/x) atTop (𝓝 0) := by
  simpa only [div_eq_mul_inv, mul_zero] using
    (tendsto_const_nhds.mul tendsto_inv_atTop_zero :
      Tendsto (fun x : ℝ => C * x⁻¹) atTop (𝓝 (C * 0)))

lemma inverse_envelope_antitone {C ell : ℝ} (hC : 0 ≤ C) (he : 0 < ell) :
    AntitoneOn (fun x : ℝ => C/x) (Ici ell) := by
  intro x hx y hy hxy
  exact div_le_div_of_nonneg_left hC (he.trans_le hx) hxy

/-- Restoring the concrete interaction coefficient returns the MS generator. -/
theorem msUVData_rawGenerator (r m2 xStar ell x : ℝ) :
    (msUVData r m2 xStar ell).rawGenerator x = msGenerator x r m2 :=
  ms_raw_from_interaction r m2 xStar x

end Inflation

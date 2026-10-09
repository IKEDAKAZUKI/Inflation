import Mukanov.MS.OscillatoryTail

/-! A second integration by parts on the ACTUAL ordered dressed MS matrix
kernel. This proves a sharp remainder for the existing improper-integral
selector and existing boundary term, without replacing either by a new kernel.
The independent six-frequency coordinate expansion is not assumed. -/
namespace Mukanov
open Filter Topology Set MeasureTheory
open scoped Matrix.Norms.L2Operator

noncomputable def msCommutator (J : Mat4) : Mat4 := J*BS4.kBS4-BS4.kBS4*J

lemma msCommutator_norm (J : Mat4) : ‖msCommutator J‖≤2*‖J‖ := by
  have h := norm_sub_le (J*BS4.kBS4) (BS4.kBS4*J)
  have h1 := norm_mul_le J BS4.kBS4
  have h2 := norm_mul_le BS4.kBS4 J
  rw [kBS4_opNorm,mul_one] at h1
  rw [kBS4_opNorm,one_mul] at h2
  exact h.trans (by linarith)

lemma msCommutator_derivative {J : ℝ → Mat4} {J' : Mat4} {x : ℝ}
    (hJ : HasDerivAt J J' x) : HasDerivAt (fun u=>msCommutator (J u)) (msCommutator J') x := by
  have hh := ((hJ.mul (hasDerivAt_const x BS4.kBS4)).sub ((hasDerivAt_const x BS4.kBS4).mul hJ))
  change HasDerivAt ((J*(fun _=>BS4.kBS4))-(fun _=>BS4.kBS4)*J) _ x
  simpa only [msCommutator,zero_mul,mul_zero,add_zero,zero_add] using hh

lemma msOscillatoryKernel_derivative (r t : ℝ) :
    HasDerivAt (msOscillatoryKernel r) ((-4:ℝ) • msFastPrimitive r t) t := by
  have hc := (((hasDerivAt_id t).const_mul 2).cos).smul_const (msModeTensor r msQuadratureZ)
  have hs := (((hasDerivAt_id t).const_mul 2).sin).smul_const (msModeTensor r msQuadratureQ)
  have he : (fun u=>Real.cos (2*u) • msModeTensor r msQuadratureZ+
      Real.sin (2*u) • msModeTensor r msQuadratureQ)=msOscillatoryKernel r := by
    funext u
    exact (msOscillatoryKernel_scalar r u).symm
  have hh := hc.add hs
  simp only [id_eq,mul_one] at hh
  change HasDerivAt (fun u=>Real.cos (2*u) • msModeTensor r msQuadratureZ+Real.sin (2*u) • msModeTensor r msQuadratureQ) _ t at hh
  rw [he] at hh
  convert! hh using 1
  simp only [msFastPrimitive,smul_sub,smul_smul]
  module

/-- A second bounded fast primitive, preserving matrix multiplication order. -/
noncomputable def msSecondFast (r t : ℝ) : Mat4 :=
  (1/4:ℝ) • msOscillatoryKernel r t-(r/8) • msCommutator (msOscillatoryKernel r t)

lemma msSecondFast_derivative (r t : ℝ) :
    HasDerivAt (msSecondFast r)
      (-msFastPrimitive r t+(r/2) • msCommutator (msFastPrimitive r t)) t := by
  have h := msOscillatoryKernel_derivative r t
  have hh := (h.const_smul (1/4:ℝ)).sub ((msCommutator_derivative h).const_smul (r/8))
  convert! hh using 1
  simp only [msCommutator,Matrix.smul_mul,Matrix.mul_smul,smul_sub,smul_smul]
  module

lemma msSecondFast_bound (r t : ℝ) :
    ‖msSecondFast r t‖≤ msFastConstant r*(1+|r|)/2 := by
  have hK := msOscillatoryKernel_bound r t
  have hC := (msCommutator_norm (msOscillatoryKernel r t)).trans
    (mul_le_mul_of_nonneg_left hK (by norm_num : (0:ℝ)≤2))
  have h := norm_sub_le ((1/4:ℝ) • msOscillatoryKernel r t)
    ((r/8) • msCommutator (msOscillatoryKernel r t))
  norm_num only [norm_smul,Real.norm_eq_abs,abs_div,abs_one,abs_of_pos (by norm_num : (0:ℝ)<4),abs_of_pos (by norm_num : (0:ℝ)<8)] at h
  have hc := mul_le_mul_of_nonneg_left hC (div_nonneg (abs_nonneg r) (by norm_num : (0:ℝ)≤8))
  change ‖msSecondFast r t‖≤_ at h ⊢
  nlinarith

noncomputable def msSecondRotated (r xStar x : ℝ) : Mat4 :=
  rotateKernel (msConstantPhase r xStar x) (msSecondFast r (x-xStar))
noncomputable def msSecondBoundary (r xStar x : ℝ) : Mat4 := (1/x^2) • msSecondRotated r xStar x
noncomputable def msSecondRemainder (r xStar x : ℝ) : Mat4 :=
  (-2/x^3) • msSecondRotated r xStar x+(r/(2*x^3)) •
    rotateKernel (msConstantPhase r xStar x) (msCommutator (msSecondFast r (x-xStar)))

lemma msSecondBoundary_derivative (r : ℝ) {xStar x : ℝ} (hs : 0<xStar) (hx : 0<x) :
    HasDerivAt (msSecondBoundary r xStar)
      (msDifferentiatedRemainder r xStar x+msSecondRemainder r xStar x) x := by
  have hJ : HasDerivAt (fun u=>msSecondFast r (u-xStar))
      (-msFastPrimitive r (x-xStar)+(r/2) • msCommutator (msFastPrimitive r (x-xStar))) x := by
    simpa only [Function.comp_def,id_eq,one_smul] using
      (msSecondFast_derivative r (x-xStar)).scomp x ((hasDerivAt_id x).sub_const xStar)
  have hrot := rotateKernel_derivative (msConstantPhase_derivative r hs hx) hJ
  have hi : HasDerivAt (fun u : ℝ=>1/u^2) (-2/x^3) x := by
    have hh := ((hasDerivAt_id x).pow 2).inv (pow_ne_zero 2 hx.ne')
    simp only [id_eq,Nat.reduceSub,pow_one,mul_one,Pi.pow_apply] at hh
    change HasDerivAt (fun u : ℝ=>(u^2)⁻¹) (-(2*x)/(x^2)^2) x at hh
    convert! hh using 1
    · funext u; simp
    · field_simp <;> ring
  have hh := hi.smul hrot
  change HasDerivAt ((fun u : ℝ=>1/u^2) • (fun u=>rotateKernel (msConstantPhase r xStar u)
    (msSecondFast r (u-xStar)))) _ x
  convert! hh using 1
  simp only [msDifferentiatedRemainder,msSecondRemainder,msSecondRotated,msRotatedFast,
    msCommutator,rotateKernel,Matrix.mul_add,Matrix.add_mul,Matrix.mul_sub,Matrix.sub_mul,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_neg,Matrix.neg_mul,smul_add,smul_sub,smul_smul]
  have he : (1/x^2)*(r/(2*x))=r/(2*x^3) := by field_simp <;> ring
  have hf : (1/x^2)*(r/2)=r/(2*x^2) := by ring
  rw [he,hf] <;> module

lemma msSecondBoundary_bound (r xStar : ℝ) {x : ℝ} (hx : 0<x) :
    ‖msSecondBoundary r xStar x‖≤(msFastConstant r*(1+|r|)/2)/x^2 := by
  unfold msSecondBoundary msSecondRotated
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (one_div_nonneg.mpr (sq_nonneg x))]
  exact (mul_le_mul_of_nonneg_left ((rotateKernel_opNorm_le _ _).trans (msSecondFast_bound r (x-xStar)))
    (one_div_nonneg.mpr (sq_nonneg x))).trans_eq (by ring)

lemma msSecondRemainder_bound (r xStar : ℝ) {x : ℝ} (hx : 0<x) :
    ‖msSecondRemainder r xStar x‖≤(msFastConstant r*(1+|r|)*(2+|r|)/2)/x^3 := by
  let C := msFastConstant r*(1+|r|)/2
  have hJ : ‖msSecondFast r (x-xStar)‖≤C := msSecondFast_bound r (x-xStar)
  have hrot := (rotateKernel_opNorm_le (msConstantPhase r xStar x) (msSecondFast r (x-xStar))).trans hJ
  have hcom := (rotateKernel_opNorm_le (msConstantPhase r xStar x) (msCommutator (msSecondFast r (x-xStar)))).trans
    ((msCommutator_norm _).trans (mul_le_mul_of_nonneg_left hJ (by norm_num : (0:ℝ)≤2)))
  have h := norm_add_le ((-2/x^3) • msSecondRotated r xStar x)
    ((r/(2*x^3)) • rotateKernel (msConstantPhase r xStar x) (msCommutator (msSecondFast r (x-xStar))))
  simp only [norm_smul,Real.norm_eq_abs,abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2),abs_mul,
    abs_of_pos (pow_pos hx 3)] at h
  have h1 := mul_le_mul_of_nonneg_left hrot (show 0≤2/x^3 by positivity)
  have h2 := mul_le_mul_of_nonneg_left hcom (show 0≤|r|/(2*x^3) by positivity)
  change ‖msSecondRemainder r xStar x‖≤_
  change ‖msSecondRemainder r xStar x‖≤_ at h
  calc
    _ ≤ _ := h
    _ ≤ (2/x^3)*C+(|r|/(2*x^3))*(2*C) := add_le_add h1 h2
    _ = _ := by dsimp [C];ring

lemma inverse_cube_integrable {X : ℝ} (hX : 0<X) :
    IntegrableOn (fun u : ℝ=>1/u^3) (Ioi X) := by
  simpa [Real.rpow_neg_ofNat] using integrableOn_Ioi_rpow_of_lt (by norm_num : (-3:ℝ)< -1) hX

lemma inverse_cube_integral {X : ℝ} (hX : 0<X) :
    (∫u in Ioi X,(1/u^3:ℝ))=1/(2*X^2) := by
  have h := integral_Ioi_rpow_of_lt (by norm_num : (-3:ℝ)< -1) hX
  norm_num [Real.rpow_neg_ofNat] at h
  convert! h using 1 <;> ring

lemma msSecondRemainder_continuous (r : ℝ) {xStar : ℝ} (hs : 0<xStar) :
    ContinuousOn (msSecondRemainder r xStar) (Ioi 0) := by
  intro x hx
  have hphase := (msConstantPhase_derivative r hs hx).continuousAt
  have hne : x≠0 := ne_of_gt hx
  have hcube : x^3≠0 := pow_ne_zero 3 hne
  have h2cube : (2:ℝ)*x^3≠0 := mul_ne_zero (by norm_num) hcube
  have hfast : ContinuousAt (fun u=>msSecondFast r (u-xStar)) x := by
    simpa only [Function.comp_def,id_eq] using
      ((msSecondFast_derivative r (x-xStar)).scomp x ((hasDerivAt_id x).sub_const xStar)).continuousAt
  have hh : ContinuousAt (msSecondRemainder r xStar) x := by
    unfold msSecondRemainder msSecondRotated msCommutator rotateKernel
    simp only [bsRotation4_scalar_form]
    fun_prop
  exact hh.continuousWithinAt

lemma msSecondBoundary_tendsto (r xStar : ℝ) :
    Tendsto (msSecondBoundary r xStar) atTop (𝓝 (0:Mat4)) := by
  have ht : Tendsto (fun x : ℝ=>(msFastConstant r*(1+|r|)/2)/x^2) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv,inv_pow] using
      (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.pow 2) :
        Tendsto (fun x : ℝ=>(msFastConstant r*(1+|r|)/2)*(x⁻¹)^2) atTop (𝓝 ((msFastConstant r*(1+|r|)/2)*0^2)))
  apply squeeze_zero_norm' _ ht
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  exact msSecondBoundary_bound r xStar hx

lemma msSecondRemainder_integrable (r : ℝ) {xStar X : ℝ} (hs : 0<xStar) (hX : 0<X) :
    IntegrableOn (msSecondRemainder r xStar) (Ioi X) := by
  let C := msFastConstant r*(1+|r|)*(2+|r|)/2
  have hi : IntegrableOn (fun x : ℝ=>C/x^3) (Ioi X) := by
    change Integrable (fun u : ℝ=>C/u^3) (volume.restrict (Ioi X))
    convert! (inverse_cube_integrable hX).const_mul C using 1 <;> funext u <;> ring
  apply hi.mono' (((msSecondRemainder_continuous r hs).mono (Ioi_subset_Ioi hX.le)).aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact msSecondRemainder_bound r xStar (hX.trans hx)

/-- Sharp inverse-square remainder for the original conditional matrix
integral, with the same OLD boundary term. No unknown integral or solution
bound is an input. -/
theorem ms_actual_matrix_sharp_tail (r : ℝ) {xStar X : ℝ} (hs : 0<xStar) (hX : 0<X) :
    ImproperIntegrableAtTop (msDressedOscillation r xStar) X ∧
    ‖improperIntegralAtTop (msDressedOscillation r xStar) X+msBoundaryTerm r xStar X‖≤
      msFastConstant r*(1+|r|)*(4+|r|)/(4*X^2) := by
  have hR1 := msDifferentiatedRemainder_integrable r hs hX
  have hR2 := msSecondRemainder_integrable r hs hX
  have hp := conditional_tail_from_primitive hX (msDifferentiatedRemainder_continuous r hs)
    (msSecondRemainder_continuous r hs) (fun u hu=>msSecondBoundary_derivative r hs hu)
    (msSecondBoundary_tendsto r xStar) hR2
  have hi := intervalIntegral_tendsto_integral_Ioi X hR1 tendsto_id
  have he : (∫u in Ioi X,msDifferentiatedRemainder r xStar u)=
      -msSecondBoundary r xStar X-∫u in Ioi X,msSecondRemainder r xStar u := tendsto_nhds_unique hi hp
  let C := msFastConstant r*(1+|r|)*(2+|r|)/2
  have hdom : IntegrableOn (fun u : ℝ=>C/u^3) (Ioi X) := by
    change Integrable (fun u : ℝ=>C/u^3) (volume.restrict (Ioi X))
    convert! (inverse_cube_integrable hX).const_mul C using 1 <;> funext u <;> ring
  have hbound : ‖∫u in Ioi X,msSecondRemainder r xStar u‖≤C/(2*X^2) := by
    calc
      _ ≤ ∫u in Ioi X,‖msSecondRemainder r xStar u‖ := norm_integral_le_integral_norm _
      _ ≤ ∫u in Ioi X,C/u^3 := by
        apply integral_mono_ae hR2.norm hdom
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        exact msSecondRemainder_bound r xStar (hX.trans hu)
      _ = _ := by
        have hf : (fun u : ℝ=>C/u^3)=(fun u=>C*(1/u^3)) := by funext u;ring
        rw [hf,integral_const_mul,inverse_cube_integral hX]
        ring
  have hK := ms_oscillatory_tail r hs hX
  refine ⟨hK.1,?_⟩
  rw [hK.2.1]
  have halg : -msBoundaryTerm r xStar X-(∫u in Ioi X,msDifferentiatedRemainder r xStar u)+
      msBoundaryTerm r xStar X= -(∫u in Ioi X,msDifferentiatedRemainder r xStar u) := by abel
  rw [halg,norm_neg,he]
  calc
    _ ≤ ‖msSecondBoundary r xStar X‖+‖∫u in Ioi X,msSecondRemainder r xStar u‖ := by
      simpa only [norm_neg] using norm_sub_le (-msSecondBoundary r xStar X) (∫u in Ioi X,msSecondRemainder r xStar u)
    _ ≤ (msFastConstant r*(1+|r|)/2)/X^2+C/(2*X^2) := add_le_add (msSecondBoundary_bound r xStar hX) hbound
    _ = _ := by dsimp [C];ring

end Mukanov

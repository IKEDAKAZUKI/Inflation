import Inflation.Ultraviolet.ChannelPeriodicity

namespace Inflation
open MeasureTheory Set Filter Topology
open scoped Matrix.Norms.L2Operator ComplexOrder

noncomputable def preparationReducedFlow (d : UVKernelData) (W F : ℝ → Mat4)
    (x t : ℝ) : Mat4 := W x*(F t)⁻¹*(bsRotation4 (d.theta t))⁻¹

/-- Remove the actual local free rotation, preserving factor order. -/
theorem preparationReducedFlow_identity (d : UVKernelData) (W F : ℝ → Mat4) (x t : ℝ)
    (htail : W t=restoredFundamental d.rawFrame F t) :
    fundamentalFlow W x t*d.freeFrame t=preparationReducedFlow d W F x t := by
  unfold fundamentalFlow preparationReducedFlow
  rw [htail]
  unfold restoredFundamental UVKernelData.rawFrame
  rw [Matrix.mul_inv_rev,Matrix.mul_inv_rev]
  simp only [mul_assoc]
  have hR : (d.freeFrame t)⁻¹*d.freeFrame t=1 :=
    paperSymplectic_inv_mul (freeRotation4_symplectic (t-d.xStar))
  rw [hR,mul_one]

theorem preparationReducedFlow_systemDet (d : UVKernelData) (W F : ℝ → Mat4) (x t : ℝ)
    (htail : W t=restoredFundamental d.rawFrame F t) :
    Matrix.det (systemBlock (preparationReducedFlow d W F x t)) =
      Matrix.det (systemBlock (fundamentalFlow W x t)) := by
  rw [← preparationReducedFlow_identity d W F x t htail]
  exact systemDet_mul_freeRotation _ (t-d.xStar)

lemma norm_le_two_of_unit_error {A : Mat4} (hA : ‖A-1‖  ≤  1) : ‖A‖  ≤  2 := by
  have hn := norm_add_le (A-1) (1:Mat4)
  rw [sub_add_cancel,norm_one] at hn
  linarith

lemma ordered_rotation_sum_bound (W J K B C : Mat4) (hB : ‖B‖=1) (hC : ‖C‖=1) :
    ‖W*J*B+W*K*C‖  ≤  ‖W‖*(‖J-1‖+‖K-1‖+‖B+C‖) := by
  have he : W*J*B+W*K*C=W*((J-1)*B+(K-1)*C+(B+C)) := by noncomm_ring
  rw [he]
  apply (norm_mul_le _ _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg W)
  calc
    _  ≤  ‖(J-1)*B+(K-1)*C‖+‖B+C‖ := norm_add_le _ _
    _  ≤  (‖(J-1)*B‖+‖(K-1)*C‖)+‖B+C‖ := add_le_add (norm_add_le _ _) le_rfl
    _  ≤  (‖J-1‖*‖B‖+‖K-1‖*‖C‖)+‖B+C‖ :=
      add_le_add (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)) le_rfl
    _ = _ := by rw [hB,hC]; ring

lemma preparationReducedFlow_norm (d : UVKernelData) (W F : ℝ → Mat4) (x t : ℝ)
    (hsmall : ‖(F t)⁻¹-1‖ ≤ 1) :
    ‖preparationReducedFlow d W F x t‖  ≤  2*‖W x‖ := by
  have hi : ‖(bsRotation4 (d.theta t))⁻¹‖=1 :=
    orthogonal4_inverse_opNorm (BS4.rotation4_orthogonal _)
  unfold preparationReducedFlow
  calc
    _  ≤  ‖W x*(F t)⁻¹‖*‖(bsRotation4 (d.theta t))⁻¹‖ := norm_mul_le _ _
    _  ≤  (‖W x‖*‖(F t)⁻¹‖)*1 := mul_le_mul (norm_mul_le _ _) hi.le (norm_nonneg _) (by positivity)
    _  ≤  2*‖W x‖ := by nlinarith [norm_le_two_of_unit_error hsmall,norm_nonneg (W x)]

noncomputable def flowResponse (W : ℝ → Mat4) (x t : ℝ) : ℝ :=
  Matrix.det (systemBlock (fundamentalFlow W x t))
noncomputable def flowNoise (W : ℝ → Mat4) (VE : Mat2) (x t : ℝ) : Mat2 :=
  msChannelNoise (environmentBlock (fundamentalFlow W x t)) VE

/-- Both invariants of the actual flow, for one fixed environment. -/
theorem raw_channel_periodic_of_tail (d : UVKernelData) {F W : ℝ → Mat4}
    {xMin cK a c C0 : ℝ} (h : UVHypotheses d xMin cK) (hC0 : 1 ≤ C0)
    (hbF : ∃ b ≥ a,∀ t ≥ b,‖(F t)⁻¹-1‖ ≤ C0*(d.epsOsc t+d.epsRem t))
    (htail : ∀ t>a,W t=restoredFundamental d.rawFrame F t)
    (hW : ∀ u>c,IsPaperSymplectic (W u)) (VE : Mat2) (hVE : VE.PosSemidef)
    (x : ℝ) (hx : c<x) :
    ∀ᶠ t in atTop,
      |flowResponse W x (periodShift d.rInf t)-flowResponse W x t|+
        |Matrix.det (flowNoise W VE x (periodShift d.rInf t))-Matrix.det (flowNoise W VE x t)|  ≤
          (8*C0*‖W x‖^2*(1+2*Matrix.det VE*(1+4*‖W x‖^2)))*d.epsUV t ∧
      |Real.sqrt (Matrix.det (flowNoise W VE x (periodShift d.rInf t)))-
        Real.sqrt (Matrix.det (flowNoise W VE x t))|  ≤
          (environmentSymplecticEigenvalue VE*(8*C0*‖W x‖^2))*d.epsUV t := by
  obtain ⟨b0,_hba,hbb⟩ := hbF
  have hC : 0 ≤ C0 := by linarith
  have ht : Tendsto (fun t => C0*(d.epsOsc t+d.epsRem t)) atTop (𝓝 (0:ℝ)) := by
    simpa using (h.epsOsc_tends.add h.epsRem_tends).const_mul C0
  filter_upwards [eventually_ge_atTop b0,
    ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),
    eventually_gt_atTop a,eventually_gt_atTop c,eventually_ge_atTop xMin]
    with t htb0 htSmall hta htc htMin
  let s := periodShift d.rInf t
  have hts : t ≤ s := periodShift_ge h.rInf_ne_zero (h.xMin_pos.le.trans htMin)
  have hsMin : xMin ≤ s := htMin.trans hts
  have hanti : d.epsOsc s+d.epsRem s ≤ d.epsOsc t+d.epsRem t :=
    add_le_add (h.epsOsc_antitone htMin hsMin hts) (h.epsRem_antitone htMin hsMin hts)
  have hFt := hbb t htb0
  have hFs := (hbb s (htb0.trans hts)).trans (mul_le_mul_of_nonneg_left hanti hC)
  have hQt := preparationReducedFlow_norm d W F x t (hFt.trans htSmall.le)
  have hQs := preparationReducedFlow_norm d W F x s (hFs.trans htSmall.le)
  have hrot := bsRotation4_inverse_onePeriod h htMin
  have hsum := ordered_rotation_sum_bound (W x) ((F s)⁻¹) ((F t)⁻¹)
    ((bsRotation4 (d.theta s))⁻¹) ((bsRotation4 (d.theta t))⁻¹)
    (orthogonal4_inverse_opNorm (BS4.rotation4_orthogonal _))
    (orthogonal4_inverse_opNorm (BS4.rotation4_orthogonal _))
  have hbracket : ‖(F s)⁻¹-1‖+‖(F t)⁻¹-1‖+
      ‖(bsRotation4 (d.theta s))⁻¹+(bsRotation4 (d.theta t))⁻¹‖  ≤  2*C0*d.epsUV t := by
    have hp := mul_le_mul_of_nonneg_right hC0 (h.epsTurn_nonneg t htMin)
    change ‖(F s)⁻¹-1‖+‖(F t)⁻¹-1‖+
      ‖(bsRotation4 (d.theta s))⁻¹+(bsRotation4 (d.theta t))⁻¹‖  ≤
        2*C0*(d.epsOsc t+d.epsRem t+d.epsTurn t)
    dsimp [s] at *
    nlinarith only [hFt,hFs,hrot,hp,h.epsTurn_nonneg t htMin]
  have hQsum : ‖preparationReducedFlow d W F x s+preparationReducedFlow d W F x t‖  ≤
      2*C0*‖W x‖*d.epsUV t := by
    apply hsum.trans
    calc
      _  ≤  ‖W x‖*(2*C0*d.epsUV t) := mul_le_mul_of_nonneg_left hbracket (norm_nonneg _)
      _ = _ := by ring
  have hdt := preparationReducedFlow_systemDet d W F x t (htail t hta)
  have hds := preparationReducedFlow_systemDet d W F x s (htail s (hta.trans_le hts))
  have hdet : |flowResponse W x s-flowResponse W x t|  ≤  (8*C0*‖W x‖^2)*d.epsUV t := by
    change |Matrix.det (systemBlock (fundamentalFlow W x s))-
      Matrix.det (systemBlock (fundamentalFlow W x t))| ≤ _
    rw [← hds,← hdt]
    apply (systemDet_antiperiodic_bound _ _).trans
    calc
      _  ≤  (2*‖W x‖+2*‖W x‖)*(2*C0*‖W x‖*d.epsUV t) :=
        mul_le_mul (add_le_add hQs hQt) hQsum (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have htau (u : ℝ) (he : Matrix.det (systemBlock (preparationReducedFlow d W F x u))=
      flowResponse W x u) (hn : ‖preparationReducedFlow d W F x u‖ ≤ 2*‖W x‖) :
      |flowResponse W x u| ≤ 4*‖W x‖^2 := by
    rw [← he]
    have hb := (systemBlock_opNorm_le (preparationReducedFlow d W F x u)).trans hn
    have hd := abs_det_le_opNorm_sq (systemBlock (preparationReducedFlow d W F x u))
    have hsq := pow_le_pow_left₀ (norm_nonneg (systemBlock (preparationReducedFlow d W F x u))) hb 2
    nlinarith only [hd,hsq]
  have hSt : IsPaperSymplectic (fundamentalFlow W x t) :=
    paperSymplectic_mul (hW x hx) (paperSymplectic_inverse (hW t htc))
  have hSs : IsPaperSymplectic (fundamentalFlow W x s) :=
    paperSymplectic_mul (hW x hx) (paperSymplectic_inverse (hW s (htc.trans_le hts)))
  have hy := paper_dilation_noise_difference_bounds hSt hSs hVE (htau t hdt hQt) (htau s hds hQs)
  change |Matrix.det (flowNoise W VE x s)-Matrix.det (flowNoise W VE x t)|  ≤
      2*Matrix.det VE*(1+4*‖W x‖^2)*|flowResponse W x s-flowResponse W x t| ∧
    |Real.sqrt (Matrix.det (flowNoise W VE x s))-Real.sqrt (Matrix.det (flowNoise W VE x t))|  ≤
      environmentSymplecticEigenvalue VE*|flowResponse W x s-flowResponse W x t| at hy
  have henv := hVE.det_nonneg
  constructor
  · calc
      _  ≤  (1+2*Matrix.det VE*(1+4*‖W x‖^2))*|flowResponse W x s-flowResponse W x t| := by
        nlinarith [hy.1]
      _  ≤  (1+2*Matrix.det VE*(1+4*‖W x‖^2))*((8*C0*‖W x‖^2)*d.epsUV t) :=
        mul_le_mul_of_nonneg_left hdet (by positivity)
      _ = _ := by ring
  · apply hy.2.trans
    calc
      _  ≤  environmentSymplecticEigenvalue VE*((8*C0*‖W x‖^2)*d.epsUV t) :=
        mul_le_mul_of_nonneg_left hdet (Real.sqrt_nonneg _)
      _ = _ := by ring

/-- The data exported to the original target has no free propagator or limit. -/
noncomputable def constructedUVData (W Sigma : ℝ → Mat4) (VE : Mat2) (eps : ℝ → ℝ) :
    PersistentPropagatorData where
  S := fundamentalFlow W
  sigmaIn := Sigma
  sigmaE := VE
  epsIn := eps
  limitCovariance := fun x => symplecticVacuumCovariance (W x)

/-- Uncertainty is transported for arbitrary input covariance, not only vacuum. -/
theorem covariance4_uncertainty_transport {S V : Mat4} (hS : IsPaperSymplectic S)
    (hV : (covariance4Uncertainty V).PosSemidef) :
    (covariance4Uncertainty (S*V*S.transpose)).PosSemidef := by
  have hOmega : complexify4 S*complexify4 omega4*complexify4 S.transpose=complexify4 omega4 := by
    rw [← complexify4_mul S omega4,← complexify4_mul (S*omega4) S.transpose,hS]
  have he : covariance4Uncertainty (S*V*S.transpose)=
      complexify4 S*covariance4Uncertainty V*(complexify4 S).conjTranspose := by
    unfold covariance4Uncertainty
    simp only [complexify4_mul,complexify4_conjTranspose,Matrix.mul_add,Matrix.add_mul,
      Matrix.mul_smul,Matrix.smul_mul,hOmega]
  rw [he]
  exact hV.mul_mul_conjTranspose_same (complexify4 S)

/-- The continuous-coefficient state/channel conclusion, constructed from the
canonical Volterra solution and its raw continuation. Concrete MS and BD
identification are not inputs or conclusions of this general theorem. -/
theorem uv_continuous_state_channel {d : UVKernelData} {xMin cK a : ℝ}
    (h : UVHypotheses d xMin cK) (ha : xMin ≤ a)
    (hsmall : ∀ t∈Ici a,‖d.P t‖ ≤ (1/2:ℝ))
    (hr : AEStronglyMeasurable d.KremRot (volume.restrict (Ici a)))
    (hm : AEStronglyMeasurable
      (fun t => nearIdentityGenerator (d.P t) (d.KoscRot t) (d.KremRot t))
      (volume.restrict (Ici a)))
    (hco : ContinuousOn d.KoscRot (Ioi xMin))
    (hcL : ContinuousOn
      (fun t => nearIdentityGenerator (d.P t) (d.KoscRot t) (d.KremRot t)) (Ioi a))
    (hK : ∀ t>a,(d.KoscRot t+d.KremRot t).transpose*omega4+
      omega4*(d.KoscRot t+d.KremRot t)=0)
    (hTheta : ContinuousOn (fun u => d.r u/u) (Ioi xMin))
    (hcRaw : ContinuousOn d.rawGenerator (Ioi 0))
    (hRaw : ∀ t>0,(d.rawGenerator t).transpose*omega4+omega4*d.rawGenerator t=0)
    (Sigma : ℝ → Mat4) (eps : ℝ → ℝ)
    (hIn : ∀ t ≥ xMin,‖Sigma t-(1/2:ℝ) • (1:Mat4)‖ ≤ eps t)
    (hEps : Tendsto eps atTop (𝓝 0)) (VE : Mat2) (hVE : VE.PosSemidef)
    (x : ℝ) (hx : 0<x) :
    let hL := uv_transformed_generator_integrable h ha hsmall hr hm
    let F := dressedFundamental a d.P d.KoscRot d.KremRot hL
    ∃ c : ℝ, ∃ W : ℝ → Mat4, 0<c ∧ c<x ∧ c ≤ a ∧
      (∀ u>c,HasDerivAt W (d.rawGenerator u*W u) u) ∧
      (∀ u>c,IsPaperSymplectic (W u)) ∧
      (∀ u>a,W u=restoredFundamental d.rawFrame F u) ∧
      UVStateChannelConclusion d (constructedUVData W Sigma VE eps) x ∧
      (covariance4Uncertainty (symplecticVacuumCovariance (W x))).PosSemidef ∧
      (∀ t>c,(covariance4Uncertainty (Sigma t)).PosSemidef →
        (covariance4Uncertainty ((constructedUVData W Sigma VE eps).covariance x t)).PosSemidef) ∧
      Tendsto (fun t => (constructedUVData W Sigma VE eps).covariance x t) atTop
        (𝓝 (symplecticVacuumCovariance (W x))) ∧
      (∀ᶠ t in atTop,
        |Real.sqrt (Matrix.det (flowNoise W VE x (periodShift d.rInf t)))-
          Real.sqrt (Matrix.det (flowNoise W VE x t))|  ≤
            (environmentSymplecticEigenvalue VE*(8*uvLinearConstant cK*‖W x‖^2))*d.epsUV t) := by
  dsimp only
  obtain ⟨c,W,hc0,hcx,hca,hd,hs,he,hQ,CS,bS,hCS,hxbS,hstate,htend⟩ :=
    uv_canonical_raw_state_positive_scale h ha hsmall hr hm hco hcL hK hTheta hcRaw hRaw
      Sigma eps hIn hEps x hx
  have hC0 : 1 ≤ uvLinearConstant cK := by
    unfold uvLinearConstant
    have hck := h.cK_nonneg
    exact le_add_of_nonneg_right (by positivity)
  obtain ⟨_htF,_hdF,_hsF,bF,hba,hbf⟩ :=
    uv_canonical_quantitative_construction h ha hsmall hr hm hco hcL hK
  have hperiod := raw_channel_periodic_of_tail d h hC0
    ⟨bF,hba,fun t ht => (hbf t ht).2⟩ he hs VE hVE x hcx
  obtain ⟨bC,hbc⟩ := eventually_atTop.mp hperiod
  let Cch := 8*uvLinearConstant cK*‖W x‖^2*(1+2*Matrix.det VE*(1+4*‖W x‖^2))
  have hCch : 0 ≤ Cch := by
    have hC0' : 0 ≤ uvLinearConstant cK := by linarith
    have henv := hVE.det_nonneg
    dsimp [Cch]
    positivity
  have hu : UVStateChannelConclusion d (constructedUVData W Sigma VE eps) x := by
    constructor
    refine ⟨Cch,CS,max bS bC,hCch,hCS,?_⟩
    intro t ht
    exact ⟨(hbc t ((le_max_right _ _).trans ht)).1,
      hstate t ((le_max_left _ _).trans ht)⟩
  refine ⟨c,W,hc0,hcx,hca,hd,hs,he,hu,hQ,?_,htend,?_⟩
  · intro t ht hi
    exact covariance4_uncertainty_transport
      (paperSymplectic_mul (hs x hcx) (paperSymplectic_inverse (hs t ht))) hi
  · exact hperiod.mono (fun _ ht => ht.2)

end Inflation

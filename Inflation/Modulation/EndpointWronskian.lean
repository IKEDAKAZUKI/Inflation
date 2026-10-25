import Inflation.Modulation.EndpointModes

/-! Conjugate endpoint branches and their exact weighted Wronskian. The
calculation uses analytic coefficient limits and never assigns a value to an
oscillating endpoint phase. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Modulation
open Set Filter Topology ComplexConjugate

/-- Coefficientwise conjugation identifies the actual convergent sums. -/
theorem endpointFunction_conjugate (kappa M z : ℝ) (hz : |z|<2) :
    endpointFunction (-kappa) M z=conj (endpointFunction kappa M z) := by
  have hnorm : ‖(z : ℂ)‖<2 := by simpa only [Complex.norm_real,Real.norm_eq_abs] using hz
  have hm := endpointFunction_hasSum (-kappa) M hnorm
  have hp := (endpointFunction_hasSum kappa M hnorm).star
  change HasSum (fun n => conj (endpointCoefficient kappa M n*(z : ℂ)^n))
    (conj (endpointFunction kappa M z)) at hp
  have hs : HasSum (fun n => endpointCoefficient (-kappa) M n*(z : ℂ)^n)
      (conj (endpointFunction kappa M z)) := by
    apply hp.congr_fun
    intro n
    rw [endpoint_coefficient_conjugate,map_mul,map_pow,Complex.conj_ofReal]
  exact hm.unique hs

theorem endpointMode_conjugate (kappa M : ℝ) {z : ℝ} (hz : z ∈ Ioo 0 2) :
    endpointMode (-kappa) M z=conj (endpointMode kappa M z) := by
  unfold endpointMode
  rw [endpointPhase_conjugate,endpointFunction_conjugate kappa M z (by rw [abs_of_pos hz.1];exact hz.2),map_mul]

noncomputable def endpointWronskian (kappa M z : ℝ) : ℂ :=
  (endpointG z : ℂ)*(endpointMode kappa M z*endpointModeFirst (-kappa) M z-
    endpointModeFirst kappa M z*endpointMode (-kappa) M z)

theorem endpointWronskian_hasDerivAt (kappa M : ℝ) {z : ℝ} (hz : z ∈ Ioo 0 2) :
    HasDerivAt (endpointWronskian kappa M) 0 z := by
  have hgp : HasDerivAt endpointG (2-2*z) z := by
    convert! (hasDerivAt_id z).mul ((hasDerivAt_const z (2 : ℝ)).sub (hasDerivAt_id z)) using 1 ;
      dsimp [endpointG] ; ring
  have hp := endpointMode_hasDerivAt kappa M hz
  have hp1 := endpointModeFirst_hasDerivAt kappa M hz
  have hm := endpointMode_hasDerivAt (-kappa) M hz
  have hm1 := endpointModeFirst_hasDerivAt (-kappa) M hz
  have hd := hgp.ofReal_comp.mul ((hp.mul hm1).sub (hp1.mul hm))
  have heP := endpointMode_equation kappa M hz
  have heM := endpointMode_equation (-kappa) M hz
  simp only [Complex.ofReal_neg,neg_sq] at heM
  convert! hd using 1
  simp only [Pi.mul_apply,Pi.sub_apply]
  push_cast
  linear_combination (endpointMode (-kappa) M z)*heP-(endpointMode kappa M z)*heM

theorem endpointWronskian_analytic_form (kappa M : ℝ) {z : ℝ} (hz : z ∈ Ioo 0 2) :
    endpointWronskian kappa M z=
      (endpointG z : ℂ)*(endpointFunction kappa M z*endpointFunctionFirst (-kappa) M z-
        endpointFunctionFirst kappa M z*endpointFunction (-kappa) M z)-
      2*Complex.I*kappa*endpointFunction kappa M z*endpointFunction (-kappa) M z := by
  have hg : (endpointG z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (endpointG_pos hz).ne'
  unfold endpointWronskian endpointMode endpointModeFirst endpointLogDerivative
  have he :
      (endpointG z : ℂ)*(endpointPhase kappa z*endpointFunction kappa M z*
        (endpointPhase (-kappa) z*(endpointFunctionFirst (-kappa) M z+
          Complex.I*(-kappa)/(endpointG z : ℂ)*endpointFunction (-kappa) M z))-
        endpointPhase kappa z*(endpointFunctionFirst kappa M z+
          Complex.I*kappa/(endpointG z : ℂ)*endpointFunction kappa M z)*
          (endpointPhase (-kappa) z*endpointFunction (-kappa) M z))=
      (endpointPhase kappa z*endpointPhase (-kappa) z)*
        ((endpointG z : ℂ)*(endpointFunction kappa M z*endpointFunctionFirst (-kappa) M z-
          endpointFunctionFirst kappa M z*endpointFunction (-kappa) M z)-
          2*Complex.I*kappa*endpointFunction kappa M z*endpointFunction (-kappa) M z) := by

    field_simp [hg]
    ring
  simpa only [endpointPhase_mul_opposite,one_mul,Complex.ofReal_neg] using he

theorem endpointFunction_limit_zero (kappa M : ℝ) :
    Tendsto (fun z : ℝ => endpointFunction kappa M z) (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℂ)) := by
  have h := (endpointFunction_analyticAt kappa M (z := 0) (by simp)).continuousAt.tendsto.comp
    (Complex.continuous_ofReal.tendsto (0 : ℝ))
  simpa only [Function.comp_def,Complex.ofReal_zero,endpointFunction_zero] using h.mono_left nhdsWithin_le_nhds

theorem endpointFunctionFirst_limit_zero (kappa M : ℝ) :
    Tendsto (fun z : ℝ => endpointFunctionFirst kappa M z) (𝓝[>] (0 : ℝ))
      (𝓝 (endpointFunctionFirst kappa M 0)) := by
  have h := (endpointFunctionFirst_hasDerivAt kappa M (z := 0) (by simp)).continuousAt.tendsto.comp
    (Complex.continuous_ofReal.tendsto (0 : ℝ))
  simpa only [Function.comp_def,Complex.ofReal_zero] using h.mono_left nhdsWithin_le_nhds

theorem endpointWronskian_limit (kappa M : ℝ) :
    Tendsto (endpointWronskian kappa M) (𝓝[>] (0 : ℝ)) (𝓝 (-2*Complex.I*kappa)) := by
  have hG : Tendsto (fun z : ℝ => (endpointG z : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
    have hc : Continuous (fun z : ℝ => (endpointG z : ℂ)) := by unfold endpointG;fun_prop
    simpa [endpointG] using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hp := endpointFunction_limit_zero kappa M
  have hm := endpointFunction_limit_zero (-kappa) M
  have hp1 := endpointFunctionFirst_limit_zero kappa M
  have hm1 := endpointFunctionFirst_limit_zero (-kappa) M
  have hh := (hG.mul ((hp.mul hm1).sub (hp1.mul hm))).sub
    ((((tendsto_const_nhds (x := (2*Complex.I*kappa : ℂ))).mul hp).mul hm))
  have hlim : Tendsto (fun z : ℝ => (endpointG z : ℂ)*
      (endpointFunction kappa M z*endpointFunctionFirst (-kappa) M z-
        endpointFunctionFirst kappa M z*endpointFunction (-kappa) M z)-
      2*Complex.I*kappa*endpointFunction kappa M z*endpointFunction (-kappa) M z)
      (𝓝[>] (0 : ℝ)) (𝓝 (-2*Complex.I*kappa)) := by
    simpa only [zero_mul,zero_sub,mul_one,neg_mul] using hh
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin,
    (gt_mem_nhds (by norm_num : (0 : ℝ)<2)).filter_mono nhdsWithin_le_nhds] with z hz hz2
  exact (endpointWronskian_analytic_form kappa M ⟨hz,hz2⟩).symm

/-- Exact nonzero Wronskian for every real nonzero endpoint frequency. -/
theorem endpointWronskian_exact (kappa M : ℝ) {z : ℝ} (hz : z ∈ Ioo 0 2) :
    endpointWronskian kappa M z= -2*Complex.I*kappa := by
  have hd := fun t ht => endpointWronskian_hasDerivAt kappa M (z := t) ht
  have hconst (t : ℝ) (ht : t ∈ Ioo 0 2) : endpointWronskian kappa M t=endpointWronskian kappa M 1 :=
    isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo (0 : ℝ) 2).isPreconnected
      (fun u hu => (hd u hu).differentiableAt.differentiableWithinAt)
      (fun u hu => (hd u hu).deriv) ht (by norm_num)
  have he : endpointWronskian kappa M=ᶠ[𝓝[>] (0 : ℝ)] (fun _ => endpointWronskian kappa M 1) := by
    filter_upwards [self_mem_nhdsWithin,
      (gt_mem_nhds (by norm_num : (0 : ℝ)<2)).filter_mono nhdsWithin_le_nhds] with t ht ht2
    exact hconst t ⟨ht,ht2⟩
  have hl := (endpointWronskian_limit kappa M).congr' he
  exact (hconst z hz).trans (tendsto_nhds_unique tendsto_const_nhds hl)

end Inflation.Modulation

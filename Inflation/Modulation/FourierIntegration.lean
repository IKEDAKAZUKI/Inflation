import Inflation.Modulation.LegendreBoundaryLimits

/-! Boundary-controlled integration by parts for the source Fourier integral.
Every equation concerns the same actual integral on [-1,1]. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Modulation
open MeasureTheory Set Filter Topology

lemma ae_endpoint_interior : ∀ᵐ x ∂endpointMeasure,x ∈ Ioo (-1 : ℝ) 1 := by
  change ∀ᵐ x ∂volume.restrict (Icc (-1 : ℝ) 1),x ∈ Ioo (-1 : ℝ) 1
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  exact ae_restrict_mem measurableSet_Ioo

theorem fourier_integration_by_parts (f fp : ℝ → ℂ)
    (hf : Integrable f endpointMeasure) (hfp : Integrable fp endpointMeasure)
    (hd : ∀ t ∈ Ioo (-1 : ℝ) 1,HasDerivAt f (fp t) t)
    (hl : Tendsto f (𝓝[>] (-1 : ℝ)) (𝓝 (0 : ℂ)))
    (hr : Tendsto f (𝓝[<] (1 : ℝ)) (𝓝 (0 : ℂ))) (x : ℝ) :
    fourierMoment fp 0 x= -Complex.I*x*fourierMoment f 0 x := by
  let e := fun t : ℝ => Complex.exp (Complex.I*((x*t : ℝ) : ℂ))
  have he (t : ℝ) : HasDerivAt e (Complex.I*x*e t) t := by
    have hc := (hasDerivAt_id t).ofReal_comp
    convert! ((hc.const_mul (Complex.I*x)).cexp) using 1 <;>
      simp [e,Complex.ofReal_mul] <;> ring_nf
  have hprod (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) :
      HasDerivAt (fun u => f u*e u) (fp t*e t+Complex.I*x*(f t*e t)) t := by
    convert! (hd t ht).mul (he t) using 1
    ring
  have hIf : Integrable (fun t => f t*e t) endpointMeasure := by
    have hh := fourier_moment_integrable f hf 0 x
    apply hh.congr
    filter_upwards with t
    simp [fourierIntegrand,e,Complex.ofReal_mul]
  have hId : Integrable (fun t => fp t*e t) endpointMeasure := by
    have hh := fourier_moment_integrable fp hfp 0 x
    apply hh.congr
    filter_upwards with t
    simp [fourierIntegrand,e,Complex.ofReal_mul]
  have hIsum := hId.add (hIf.const_mul (Complex.I*x))
  have hint : IntervalIntegrable (fun t => fp t*e t+Complex.I*x*(f t*e t)) volume (-1) 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num) (by finiteness)).mpr hIsum
  have hel : Tendsto e (𝓝[>] (-1 : ℝ)) (𝓝 (e (-1))) := ((he (-1)).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have her : Tendsto e (𝓝[<] (1 : ℝ)) (𝓝 (e 1)) := ((he 1).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have hL : Tendsto (fun t => f t*e t) (𝓝[>] (-1 : ℝ)) (𝓝 (0 : ℂ)) := by simpa using hl.mul hel
  have hR : Tendsto (fun t => f t*e t) (𝓝[<] (1 : ℝ)) (𝓝 (0 : ℂ)) := by simpa using hr.mul her
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (by norm_num : (-1 : ℝ)<1)
    hprod hint hL hR
  rw [intervalIntegral.integral_of_le (by norm_num),← integral_Icc_eq_integral_Ioc] at h
  change (∫ t,(fp t*e t+Complex.I*x*(f t*e t)) ∂endpointMeasure)=0-0 at h
  rw [integral_add hId (hIf.const_mul _),integral_const_mul,sub_self] at h
  dsimp [fourierMoment,fourierIntegrand]
  simp only [pow_zero,one_mul]
  change (∫ t,fp t*e t ∂endpointMeasure)= -Complex.I*x*(∫ t,f t*e t ∂endpointMeasure)
  linear_combination h

/-- Polynomial multipliers are finite linear combinations of actual derivative moments. -/
theorem fourier_polynomial_pairing (h : ℝ → ℂ) (hh : Integrable h endpointMeasure)
    (c : Fin 5 → ℂ) (x : ℝ) :
    fourierMoment (fun t => (∑ k : Fin 5,c k*(Complex.I*(t : ℂ))^(k : ℕ))*h t) 0 x=
      ∑ k : Fin 5,c k*fourierMoment h (k : ℕ) x := by
  unfold fourierMoment
  have he (t : ℝ) : fourierIntegrand (fun u => (∑ k : Fin 5,c k*(Complex.I*(u : ℂ))^(k : ℕ))*h u) 0 x t=
      ∑ k : Fin 5,c k*fourierIntegrand h (k : ℕ) x t := by
    simp only [fourierIntegrand,pow_zero,one_mul,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    ring
  simp_rw [he]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro k _
    rw [integral_const_mul]
  · intro k _
    exact (fourier_moment_integrable h hh k.val x).const_mul _

end Inflation.Modulation

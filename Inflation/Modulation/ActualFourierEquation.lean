import Inflation.Modulation.FourierIntegration

/-! The fourth-order equation is proved for the actual Fourier integral of
the constructed real odd Legendre solution. Endpoint terms are discharged. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Modulation
open MeasureTheory Set Filter Topology

theorem fourierMoment_const_mul (f : ℝ → ℂ) (c : ℂ) (x : ℝ) :
    fourierMoment (fun t => c*f t) 0 x=c*fourierMoment f 0 x := by
  unfold fourierMoment
  simp only [fourierIntegrand,pow_zero,one_mul,mul_assoc]
  rw [integral_const_mul]

theorem fourierMoment_add (f g : ℝ → ℂ) (hf : Integrable f endpointMeasure)
    (hg : Integrable g endpointMeasure) (x : ℝ) :
    fourierMoment (fun t => f t+g t) 0 x=fourierMoment f 0 x+fourierMoment g 0 x := by
  unfold fourierMoment
  simp only [fourierIntegrand,pow_zero,one_mul,add_mul]
  have hIf : Integrable (fun t => f t*Complex.exp (Complex.I*((x*t : ℝ) : ℂ))) endpointMeasure := by
    apply (fourier_moment_integrable f hf 0 x).congr
    filter_upwards with t
    simp [fourierIntegrand,Complex.ofReal_mul]
  have hIg : Integrable (fun t => g t*Complex.exp (Complex.I*((x*t : ℝ) : ℂ))) endpointMeasure := by
    apply (fourier_moment_integrable g hg 0 x).congr
    filter_upwards with t
    simp [fourierIntegrand,Complex.ofReal_mul]
  simpa only [Complex.ofReal_mul] using integral_add hIf hIg

theorem fourierMoment_sub (f g : ℝ → ℂ) (hf : Integrable f endpointMeasure)
    (hg : Integrable g endpointMeasure) (x : ℝ) :
    fourierMoment (fun t => f t-g t) 0 x=fourierMoment f 0 x-fourierMoment g 0 x := by
  have hn : (fun t => f t-g t)=(fun t => f t+(-1)*g t) := by funext t;ring
  rw [hn,fourierMoment_add _ _ hf (hg.const_mul _),fourierMoment_const_mul]
  ring

def legendreZerothOperator (r M : ℝ) (t : ℝ) : ℂ :=
  (legendreB t^2-(M : ℂ)*legendreA t+(r : ℂ)^2)*(normalizedLegendreCurve r M).value t

theorem legendre_weighted_fourier_polynomials (r M : ℝ) (hr : r ≠ 0) (x : ℝ) :
    fourierMoment (legendreWeightedValue r M) 0 x=
      fourierMoment (normalizedLegendreCurve r M).value 0 x+
      2*fourierMoment (normalizedLegendreCurve r M).value 2 x+
      fourierMoment (normalizedLegendreCurve r M).value 4 x ∧
    fourierMoment (legendreBoundaryValue r M) 0 x=
      2*Complex.I*(fourierMoment (normalizedLegendreCurve r M).value 1 x+
        fourierMoment (normalizedLegendreCurve r M).value 3 x) ∧
    fourierMoment (legendreZerothOperator r M) 0 x=
      ((r : ℂ)^2-M)*fourierMoment (normalizedLegendreCurve r M).value 0 x-
      (M+4)*fourierMoment (normalizedLegendreCurve r M).value 2 x := by
  have hh := normalizedLegendreCurve_integrable r M hr
  have h0 := fourier_polynomial_pairing _ hh (![1,0,2,0,1]) x
  have h1 := fourier_polynomial_pairing _ hh (![0,2*Complex.I,0,2*Complex.I,0]) x
  have h2 := fourier_polynomial_pairing _ hh (![(r : ℂ)^2-M,0,-(M+4),0,0]) x
  have eq0 : (fun t : ℝ => (∑ k : Fin 5,(![1,0,2,0,1] : Fin 5 → ℂ) k*(Complex.I*(t : ℂ))^(k : ℕ))*(normalizedLegendreCurve r M).value t)=
      legendreWeightedValue r M := by
    funext t
    change (∑ k : Fin 5,(![1,0,2,0,1] : Fin 5 → ℂ) k*(Complex.I*(t : ℂ))^(k : ℕ))*(normalizedLegendreCurve r M).value t=
      (1-(t : ℂ)^2)^2*(normalizedLegendreCurve r M).value t
    apply congrArg (fun u : ℂ => u*(normalizedLegendreCurve r M).value t)
    norm_num [Fin.sum_univ_succ,mul_pow,Complex.I_sq]
    ; ring
  have eq1 : (fun t : ℝ => (∑ k : Fin 5,(![0,2*Complex.I,0,2*Complex.I,0] : Fin 5 → ℂ) k*(Complex.I*(t : ℂ))^(k : ℕ))*(normalizedLegendreCurve r M).value t)=
      legendreBoundaryValue r M := by
    funext t
    change (∑ k : Fin 5,(![0,2*Complex.I,0,2*Complex.I,0] : Fin 5 → ℂ) k*(Complex.I*(t : ℂ))^(k : ℕ))*(normalizedLegendreCurve r M).value t=
      ((1-(t : ℂ)^2)*(-2*t))*(normalizedLegendreCurve r M).value t
    apply congrArg (fun u : ℂ => u*(normalizedLegendreCurve r M).value t)
    norm_num [Fin.sum_univ_succ,mul_pow,Complex.I_sq]
    ; ring_nf ; simp [Complex.I_sq]
  have eq2 : (fun t : ℝ => (∑ k : Fin 5,(![(r : ℂ)^2-M,0,-(M+4),0,0] : Fin 5 → ℂ) k*(Complex.I*(t : ℂ))^(k : ℕ))*(normalizedLegendreCurve r M).value t)=
      legendreZerothOperator r M := by
    funext t
    unfold legendreZerothOperator legendreA legendreB
    apply congrArg (fun u : ℂ => u*(normalizedLegendreCurve r M).value t)
    norm_num [Fin.sum_univ_succ,mul_pow,Complex.I_sq]
    ; ring
  rw [eq0] at h0
  rw [eq1] at h1
  rw [eq2] at h2
  constructor
  · simpa [Fin.sum_univ_succ,add_assoc] using h0
  constructor
  · simpa [Fin.sum_univ_succ,mul_add] using h1
  · rw [h2]
    norm_num [Fin.sum_univ_succ]
    ring

/-- The Legendre Fourier equation holds for the constructed profile at all real frequencies. -/
theorem actual_legendre_fourier_equation (r m : ℝ) (hr : r ≠ 0) (x : ℝ) :
    let M := physicalMassSq r m
    let F := fourierMoment (normalizedLegendreCurve r M).value
    (x : ℂ)^2*F 4 x+6*x*F 3 x+(2*(x : ℂ)^2+M+4)*F 2 x+
      6*x*F 1 x+((x : ℂ)^2+(m : ℂ)^2)*F 0 x=0 := by
  let M := physicalMassSq r m
  have hi := legendre_weighted_integrals r M hr
  have hb := legendre_actual_boundary_limits r M hr
  have h01 := fourier_integration_by_parts _ _ hi.1 hi.2.1
    (fun t ht => legendreWeightedValue_hasDerivAt r M ht) hb.1.1 hb.1.2 x
  have h12 := fourier_integration_by_parts _ _ hi.2.1 hi.2.2.1
    (fun t ht => legendreWeightedFirst_hasDerivAt r M ht) hb.2.1.1 hb.2.1.2 x
  have hG := fourier_integration_by_parts _ _ hi.2.2.2.1 hi.2.2.2.2
    (fun t ht => legendreBoundaryValue_hasDerivAt r M ht) hb.2.2.1 hb.2.2.2 x
  have hQ : Integrable (legendreZerothOperator r M) endpointMeasure :=
    endpoint_integrable_mul_continuous _ _ (normalizedLegendreCurve_integrable r M hr) (by
      unfold legendreA legendreB
      fun_prop)
  have he : fourierMoment (fun t => legendreWeightedSecond r M t-
      3*legendreBoundaryFirst r M t+legendreZerothOperator r M t) 0 x=0 := by
    unfold fourierMoment
    have hz : fourierIntegrand (fun t => legendreWeightedSecond r M t-
        3*legendreBoundaryFirst r M t+legendreZerothOperator r M t) 0 x=ᵐ[endpointMeasure] 0 := by
      filter_upwards [ae_endpoint_interior] with t ht
      simp only [fourierIntegrand,pow_zero,one_mul]
      rw [show legendreWeightedSecond r M t-3*legendreBoundaryFirst r M t+
        legendreZerothOperator r M t=0 from legendre_weighted_operator r M ht]
      simp
    rw [integral_congr_ae hz]
    simp
  have hsub : Integrable (fun t => legendreWeightedSecond r M t-3*legendreBoundaryFirst r M t) endpointMeasure :=
    hi.2.2.1.sub (hi.2.2.2.2.const_mul 3)
  rw [fourierMoment_add (fun t => legendreWeightedSecond r M t-3*legendreBoundaryFirst r M t)
    (legendreZerothOperator r M) hsub hQ x,
    fourierMoment_sub _ _ hi.2.2.1 (hi.2.2.2.2.const_mul _),fourierMoment_const_mul,
    h12,h01,hG] at he
  obtain ⟨hP0,hP1,hP2⟩ := legendre_weighted_fourier_polynomials r M hr x
  rw [hP0,hP1,hP2] at he
  dsimp only
  dsimp [M,physicalMassSq] at he ⊢
  push_cast at he ⊢
  ring_nf at he
  simp only [Complex.I_sq] at he
  linear_combination -he

end Inflation.Modulation

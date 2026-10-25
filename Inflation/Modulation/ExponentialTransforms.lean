import Inflation.Modulation.ExponentialModels

/-! Exact Gamma transforms and the finite-interval/tail decomposition of
the same exponentially damped model functions. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Modulation
open MeasureTheory Set Filter Topology

theorem imaginaryPower_eq_cpow (rho t : ℝ) (ht : 0<t) :
    imaginaryPower rho t=(t : ℂ)^(Complex.I*rho) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne'),← Complex.ofReal_log ht.le]
  unfold imaginaryPower
  congr 1
  ring

theorem endpointModel0_damped (rho x t : ℝ) (ht : 0<t) :
    endpointModel0 rho t*oscKernel x t=dampedGammaIntegrand (1+Complex.I*rho) x t := by
  unfold endpointModel0 oscKernel dampedGammaIntegrand
  rw [imaginaryPower_eq_cpow rho t ht,show (1+Complex.I*(rho : ℂ))-1=Complex.I*rho by ring]
  rw [mul_assoc,← Complex.exp_add]
  congr 1
  congr 1
  ring

theorem endpointModel1_damped (rho x t : ℝ) (ht : 0<t) :
    endpointModel1 rho t*oscKernel x t=dampedGammaIntegrand (2+Complex.I*rho) x t := by
  unfold endpointModel1
  rw [mul_assoc,endpointModel0_damped rho x t ht,dampedGamma_shift (1+Complex.I*rho) x t ht]
  congr 1
  ring

theorem endpointModels_integrable_positive (rho : ℝ) :
    IntegrableOn (endpointModel0 rho) (Ioi (0 : ℝ)) ∧
    IntegrableOn (endpointModel1 rho) (Ioi (0 : ℝ)) := by
  constructor
  · apply (dampedGamma_integrable (1+Complex.I*rho) (by simp) 0).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simpa [oscKernel] using (endpointModel0_damped rho 0 t ht).symm
  · apply (dampedGamma_integrable (2+Complex.I*rho) (by norm_num) 0).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simpa [oscKernel] using (endpointModel1_damped rho 0 t ht).symm

def gammaModelTransform (rho : ℝ) (k : ℕ) (x : ℝ) : ℂ :=
  Complex.Gamma ((k+1 : ℂ)+Complex.I*rho)*(1+Complex.I*x)^(-((k+1 : ℂ)+Complex.I*rho))

theorem endpointModel0_transform (rho x : ℝ) :
    oscIntegral (Ioi (0 : ℝ)) (endpointModel0 rho) x=gammaModelTransform rho 0 x := by
  calc
    _ = dampedGamma (1+Complex.I*rho) x := by
      unfold oscIntegral dampedGamma positiveMeasure
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact endpointModel0_damped rho x t ht
    _ = _ := by rw [dampedGamma_evaluation _ (by simp)];simp [gammaModelTransform]

theorem endpointModel1_transform (rho x : ℝ) :
    oscIntegral (Ioi (0 : ℝ)) (endpointModel1 rho) x=gammaModelTransform rho 1 x := by
  calc
    _ = dampedGamma (2+Complex.I*rho) x := by
      unfold oscIntegral dampedGamma positiveMeasure
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact endpointModel1_damped rho x t ht
    _ = _ := by rw [dampedGamma_evaluation _ (by norm_num)];norm_num [gammaModelTransform]

theorem positive_integrable_unit (f : ℝ → ℂ) (hf : IntegrableOn f (Ioi (0 : ℝ))) :
    IntegrableOn f (Icc (0 : ℝ) 1) := by
  rw [integrableOn_Icc_iff_integrableOn_Ioc (by finiteness)]
  exact hf.mono_set Ioc_subset_Ioi_self

/-- Splitting at a regular interior point preserves the actual model integral. -/
theorem oscIntegral_positive_split (f : ℝ → ℂ) (hf : IntegrableOn f (Ioi (0 : ℝ))) (x : ℝ) :
    oscIntegral (Icc (0 : ℝ) 1) f x+oscIntegral (Ioi (1 : ℝ)) f x=oscIntegral (Ioi (0 : ℝ)) f x := by
  have he : Ioc (0 : ℝ) 1∪Ioi 1=Ioi 0 := by
    ext t
    simp only [mem_union,mem_Ioc,mem_Ioi]
    constructor
    · rintro (h|h)
      · exact h.1
      · linarith
    · intro ht
      by_cases h : t≤1
      · exact Or.inl ⟨ht,h⟩
      · exact Or.inr (lt_of_not_ge h)
  have hd : Disjoint (Ioc (0 : ℝ) 1) (Ioi 1) := disjoint_left.mpr (fun _ ht hu => not_lt_of_ge ht.2 hu)
  have hF := oscIntegral_integrable (Ioi (0 : ℝ)) f hf x
  unfold oscIntegral
  rw [integral_Icc_eq_integral_Ioc,← setIntegral_union hd measurableSet_Ioi
    (hF.mono_set Ioc_subset_Ioi_self)
    (hF.mono_set (fun t ht => lt_trans (by norm_num : (0 : ℝ)<1) ht)),he]

end Inflation.Modulation

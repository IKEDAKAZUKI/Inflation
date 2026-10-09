import Mukanov.QSI.WassersteinCoupling

namespace Mukanov
open MeasureTheory ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) [IsProbabilityMeasure ρ]

/-- The genuine coupling obtained by applying two random variables to the same
sample. This preserves all shared noise and cross correlations. -/
noncomputable def synchronousCoupling (X Y : Ω → E)
    (hX : Measurable X) (hY : Measurable Y) :
    ProbabilityCoupling (Measure.map X ρ) (Measure.map Y ρ) where
  joint := Measure.map (fun z => (X z, Y z)) ρ
  probability := Measure.isProbabilityMeasure_map (hX.prodMk hY).aemeasurable
  fst_map := by rw [Measure.map_map measurable_fst (hX.prodMk hY)]; rfl
  snd_map := by rw [Measure.map_map measurable_snd (hX.prodMk hY)]; rfl

/-- The synchronous coupling cost is exactly the original joint L2 error. -/
theorem synchronousCoupling_cost (X Y : Ω → E)
    (hX : Measurable X) (hY : Measurable Y) :
    quadraticCouplingCost (synchronousCoupling ρ X Y hX hY) =
      ∫⁻ z, ENNReal.ofReal (‖X z - Y z‖^2) ∂ρ := by
  unfold quadraticCouplingCost synchronousCoupling
  rw [lintegral_map' (by fun_prop) (hX.prodMk hY).aemeasurable]

/-- Finite second moments make the synchronous cost finite; the extended
coupling infimum can then safely be compared as a real number. -/
theorem wasserstein2Sq_synchronous_upper (X Y : Ω → E)
    (hX : Measurable X) (hY : Measurable Y)
    (hX2 : MemLp X 2 ρ) (hY2 : MemLp Y 2 ρ) :
    (wasserstein2Sq (Measure.map X ρ) (Measure.map Y ρ)).toReal ≤
      ∫ z, ‖X z - Y z‖^2 ∂ρ := by
  have hc : quadraticCouplingCost (synchronousCoupling ρ X Y hX hY) =
      ENNReal.ofReal (∫ z, ‖X z - Y z‖^2 ∂ρ) := by
    rw [synchronousCoupling_cost]
    exact (ofReal_integral_eq_lintegral_ofReal (hX2.sub hY2).norm.integrable_sq
      (Filter.Eventually.of_forall fun z => sq_nonneg _)).symm
  have h := wasserstein2Sq_le_cost (synchronousCoupling ρ X Y hX hY)
  rw [hc] at h
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  simpa only [ENNReal.toReal_ofReal (integral_nonneg fun z => sq_nonneg _)] using ht

/-- The moment bound of a real Gaussian is its genuine coupling lower bound,
not a definition of the transport distance. -/
theorem gaussianReal_wasserstein_mean_lower (m₁ m₂ : ℝ) (v₁ v₂ : NNReal) :
    (m₁-m₂)^2 ≤
      (wasserstein2Sq (gaussianReal m₁ v₁) (gaussianReal m₂ v₂)).toReal := by
  simpa [Real.norm_eq_abs, sq_abs] using wasserstein2Sq_toReal_mean_lower
    (IsGaussian.memLp_two_id (μ := gaussianReal m₁ v₁))
    (IsGaussian.memLp_two_id (μ := gaussianReal m₂ v₂))

end Mukanov

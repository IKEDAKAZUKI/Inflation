import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Distributions.Gaussian.Multivariate

namespace Mukanov
open MeasureTheory ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- All probability couplings of two laws. No Gaussian restriction and no
moment or transport-bound hypothesis is part of this definition. -/
structure ProbabilityCoupling (μ ν : Measure E) where
  joint : Measure (E × E)
  probability : IsProbabilityMeasure joint
  fst_map : Measure.map Prod.fst joint = μ
  snd_map : Measure.map Prod.snd joint = ν

/-- The nonnegative extended quadratic transport cost of an actual coupling. -/
noncomputable def quadraticCouplingCost {μ ν : Measure E}
    (c : ProbabilityCoupling μ ν) : ENNReal :=
  ∫⁻ z, ENNReal.ofReal (‖z.1 - z.2‖ ^ 2) ∂c.joint

/-- Squared 2-Wasserstein transport cost as an infimum over all genuine
couplings. Empty infima and infinite costs are kept in ENNReal. -/
noncomputable def wasserstein2Sq (μ ν : Measure E) : ENNReal :=
  ⨅ c : ProbabilityCoupling μ ν, quadraticCouplingCost c

theorem wasserstein2Sq_le_cost {μ ν : Measure E} (c : ProbabilityCoupling μ ν) :
    wasserstein2Sq μ ν ≤ quadraticCouplingCost c := iInf_le _ c

noncomputable def productProbabilityCoupling (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : ProbabilityCoupling μ ν where
  joint := μ.prod ν
  probability := inferInstance
  fst_map := by simp
  snd_map := by simp

/-- Finite marginal moments imply finite moments in every coupling; no
finite-cost couplings are silently excluded from the infimum. -/
theorem coupling_memLp {μ ν : Measure E} (c : ProbabilityCoupling μ ν)
    (hμ : MemLp (fun x : E => x) 2 μ) (hν : MemLp (fun x : E => x) 2 ν) :
    MemLp (fun z : E × E => z.1 - z.2) 2 c.joint := by
  have h1 : MemLp Prod.fst 2 c.joint := by
    have h := hμ
    rw [← c.fst_map] at h
    exact h.comp_of_map measurable_fst.aemeasurable
  have h2 : MemLp Prod.snd 2 c.joint := by
    have h := hν
    rw [← c.snd_map] at h
    exact h.comp_of_map measurable_snd.aemeasurable
  exact h1.sub h2

/-- The extended transport cost equals the ordinary second moment whenever
the marginals have finite second moments. -/
theorem quadraticCouplingCost_eq_ofReal {μ ν : Measure E}
    (c : ProbabilityCoupling μ ν)
    (hμ : MemLp (fun x : E => x) 2 μ) (hν : MemLp (fun x : E => x) 2 ν) :
    quadraticCouplingCost c = ENNReal.ofReal
      (∫ z, ‖z.1 - z.2‖ ^ 2 ∂c.joint) := by
  exact (ofReal_integral_eq_lintegral_ofReal
    (coupling_memLp c hμ hν).norm.integrable_sq
    (Filter.Eventually.of_forall fun z => sq_nonneg _)).symm

/-- Normed-space L2 Jensen inequality under a probability measure. -/
theorem norm_integral_sq_le_integral_norm_sq
    {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ]
    {Z : Ω → E} (hZ : MemLp Z 2 ρ) :
    ‖∫ x, Z x ∂ρ‖ ^ 2 ≤ ∫ x, ‖Z x‖ ^ 2 ∂ρ := by
  have hn := norm_integral_le_integral_norm (f := Z) (μ := ρ)
  have hv := variance_nonneg (fun x => ‖Z x‖) ρ
  rw [variance_eq_sub hZ.norm] at hv
  change 0 ≤ (∫ x, ‖Z x‖ ^ 2 ∂ρ) - (∫ x, ‖Z x‖ ∂ρ) ^ 2 at hv
  have hz : 0 ≤ ∫ x, ‖Z x‖ ∂ρ := integral_nonneg fun x => norm_nonneg _
  nlinarith [norm_nonneg (∫ x, Z x ∂ρ)]

/-- Every genuine coupling costs at least the squared difference of the
marginal means. This is not a Bures or covariance definition of W2. -/
theorem quadraticCouplingCost_mean_lower {μ ν : Measure E}
    (c : ProbabilityCoupling μ ν)
    (hμ : MemLp (fun x : E => x) 2 μ) (hν : MemLp (fun x : E => x) 2 ν) :
    ENNReal.ofReal (‖(∫ x, x ∂μ) - (∫ y, y ∂ν)‖ ^ 2) ≤ quadraticCouplingCost c := by
  letI : IsProbabilityMeasure c.joint := c.probability
  have h1 : MemLp Prod.fst 2 c.joint := by
    have h := hμ
    rw [← c.fst_map] at h
    exact h.comp_of_map measurable_fst.aemeasurable
  have h2 : MemLp Prod.snd 2 c.joint := by
    have h := hν
    rw [← c.snd_map] at h
    exact h.comp_of_map measurable_snd.aemeasurable
  have m1 : (∫ x, x ∂μ) = ∫ z, z.1 ∂c.joint := by
    simpa only [c.fst_map] using
      (integral_map (μ := c.joint) (φ := Prod.fst)
        measurable_fst.aemeasurable (f := fun x : E => x) (by fun_prop))
  have m2 : (∫ y, y ∂ν) = ∫ z, z.2 ∂c.joint := by
    simpa only [c.snd_map] using
      (integral_map (μ := c.joint) (φ := Prod.snd)
        measurable_snd.aemeasurable (f := fun x : E => x) (by fun_prop))
  rw [quadraticCouplingCost_eq_ofReal c hμ hν, m1, m2,
    ← integral_sub (h1.integrable (by norm_num)) (h2.integrable (by norm_num))]
  exact ENNReal.ofReal_le_ofReal (norm_integral_sq_le_integral_norm_sq (h1.sub h2))

theorem wasserstein2Sq_mean_lower {μ ν : Measure E}
    (hμ : MemLp (fun x : E => x) 2 μ) (hν : MemLp (fun x : E => x) 2 ν) :
    ENNReal.ofReal (‖(∫ x, x ∂μ) - (∫ y, y ∂ν)‖ ^ 2) ≤ wasserstein2Sq μ ν := by
  exact le_iInf fun c => quadraticCouplingCost_mean_lower c hμ hν

/-- The independent product proves finiteness before any passage to Real. -/
theorem wasserstein2Sq_ne_top {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (fun x : E => x) 2 μ) (hν : MemLp (fun x : E => x) 2 ν) :
    wasserstein2Sq μ ν ≠ ⊤ := by
  have h := wasserstein2Sq_le_cost (productProbabilityCoupling μ ν)
  rw [quadraticCouplingCost_eq_ofReal _ hμ hν] at h
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h

/-- Ordinary squared W2 is used only after finiteness has been established. -/
theorem wasserstein2Sq_toReal_mean_lower {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (fun x : E => x) 2 μ) (hν : MemLp (fun x : E => x) 2 ν) :
    ‖(∫ x, x ∂μ) - (∫ y, y ∂ν)‖ ^ 2 ≤ (wasserstein2Sq μ ν).toReal := by
  have h := ENNReal.toReal_mono (wasserstein2Sq_ne_top hμ hν)
    (wasserstein2Sq_mean_lower hμ hν)
  simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using h

/-- Specialization to actual finite-dimensional Gaussian laws, allowing
singular covariances. The lower bound depends only on the means. -/
theorem multivariateGaussian_wasserstein_mean_lower
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m₁ m₂ : EuclideanSpace ℝ ι) (C₁ C₂ : Matrix ι ι ℝ) :
    ‖m₁ - m₂‖ ^ 2 ≤
      (wasserstein2Sq (multivariateGaussian m₁ C₁) (multivariateGaussian m₂ C₂)).toReal := by
  simpa using wasserstein2Sq_toReal_mean_lower
    (IsGaussian.memLp_two_id (μ := multivariateGaussian m₁ C₁))
    (IsGaussian.memLp_two_id (μ := multivariateGaussian m₂ C₂))

end Mukanov

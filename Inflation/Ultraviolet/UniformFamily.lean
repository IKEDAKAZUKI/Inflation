import Inflation.Ultraviolet.ResponseTailEstimate
import Inflation.Analysis.L1Hamiltonian

/-!
# Uniform bounds for parameter families

A shared integrable multiplier envelope, a uniform vanishing tail majorant,
a common normalized inverse estimate, and bounded finite-scale propagation
specify the family. The resulting constants precede both family parameters
and observation scales. Compact sets can be used as the indexing sets.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation
open Filter Topology Set MeasureTheory
open scoped Matrix.Norms.L2Operator

/-- Explicit common analytic controls for a family of normalized UV flows. -/
structure UniformUVHypotheses {P : Type*} (K : Set P) (I : Set ℝ)
    (d : P → UVKernelData) (W F : P → ℝ → Mat4) (VE : P → Mat2) where
  lowerScale : ℝ
  multiplierConstant : ℝ
  inverseConstant : ℝ
  finalBound : ℝ
  environmentDetBound : ℝ
  tailMajorant : ℝ → ℝ
  multiplierMajorant : ℝ → ℝ
  lowerScale_pos : 0 < lowerScale
  inverseConstant_ge_one : 1 ≤ inverseConstant
  finalBound_nonneg : 0 ≤ finalBound
  environmentDetBound_nonneg : 0 ≤ environmentDetBound
  kernels : ∀ p ∈ K, UVHypotheses (d p) lowerScale multiplierConstant
  commonMultiplier_integrable : IntegrableOn multiplierMajorant (Ici lowerScale)
  commonMultiplier_nonneg : ∀ t ≥ lowerScale, 0 ≤ multiplierMajorant t
  commonMultiplier_bound : ∀ p ∈ K, ∀ t ≥ lowerScale,
    ‖(d p).P t‖ * (‖(d p).KoscRot t‖ + ‖(d p).KremRot t‖) ≤ multiplierMajorant t
  tailMajorant_tendsto : Tendsto tailMajorant atTop (𝓝 (0 : ℝ))
  commonTail_bound : ∀ p ∈ K, ∀ t ≥ lowerScale,
    (d p).epsOsc t + (d p).epsRem t ≤ tailMajorant t
  normalizedInverse_bound : ∀ p ∈ K, ∀ t ≥ lowerScale,
    ‖(F p t)⁻¹ - 1‖ ≤ inverseConstant * ((d p).epsOsc t + (d p).epsRem t)
  restoration : ∀ p ∈ K, ∀ t ≥ lowerScale, W p t = restoredFundamental (d p).rawFrame (F p) t
  rawAC : ∀ p ∈ K, LocallyACMatrixOnIoi (W p) 0
  rawODE : ∀ p ∈ K, ∀ᵐ x, 0 < x → HasDerivAt (W p) ((d p).rawGenerator x * W p x) x
  normalized : ∀ p ∈ K,
    Tendsto (fun t => ((d p).rawFrame t)⁻¹ * W p t) atTop (𝓝 (1 : Mat4))
  symplectic : ∀ p ∈ K, ∀ x > 0, IsPaperSymplectic (W p x)
  observation_positive : ∀ x ∈ I, 0 < x
  observation_bound : ∀ p ∈ K, ∀ x ∈ I, ‖W p x‖ ≤ finalBound
  environment_psd : ∀ p ∈ K, (VE p).PosSemidef
  environment_det_bound : ∀ p ∈ K, Matrix.det (VE p) ≤ environmentDetBound

/-- A single preparation threshold controls every response in the family. -/
theorem uniform_response_periodicity {P : Type*} {K : Set P} {I : Set ℝ}
    {d : P → UVKernelData} {W F : P → ℝ → Mat4} {VE : P → Mat2}
    (h : UniformUVHypotheses K I d W F VE) :
    ∃ b : ℝ, 0 < b ∧ h.lowerScale ≤ b ∧ ∀ p ∈ K, ∀ x ∈ I, ∀ t ≥ b,
      |flowResponse (W p) x (periodShift (d p).rInf t) - flowResponse (W p) x t| ≤
        (8 * h.inverseConstant * h.finalBound ^ 2) * (d p).epsUV t ∧
      |flowResponse (W p) x t| ≤ 4 * h.finalBound ^ 2 ∧
      |flowResponse (W p) x (periodShift (d p).rInf t)| ≤ 4 * h.finalBound ^ 2 := by
  have hC : 0 ≤ h.inverseConstant := by linarith [h.inverseConstant_ge_one]
  have htail : Tendsto (fun t => h.inverseConstant * h.tailMajorant t)
      atTop (𝓝 (0 : ℝ)) := by
    simpa using h.tailMajorant_tendsto.const_mul h.inverseConstant
  obtain ⟨b, hb⟩ := eventually_atTop.mp
    (htail.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  refine ⟨max b h.lowerScale, h.lowerScale_pos.trans_le (le_max_right _ _), le_max_right _ _, ?_⟩
  intro p hp x hx t ht
  have hUV := h.kernels p hp
  have htA : h.lowerScale ≤ t := (le_max_right _ _).trans ht
  have ht0 : 0 < t := h.lowerScale_pos.trans_le htA
  let s := periodShift (d p).rInf t
  have hts : t ≤ s := periodShift_ge hUV.rInf_ne_zero ht0.le
  have hsA := htA.trans hts
  let e := (d p).epsOsc t + (d p).epsRem t
  have hanti : (d p).epsOsc s + (d p).epsRem s ≤ e :=
    add_le_add (hUV.epsOsc_antitone htA hsA hts) (hUV.epsRem_antitone htA hsA hts)
  have hFt := h.normalizedInverse_bound p hp t htA
  have hFs := (h.normalizedInverse_bound p hp s hsA).trans
    (mul_le_mul_of_nonneg_left hanti hC)
  have hsmall : h.inverseConstant * e ≤ 1 :=
    (mul_le_mul_of_nonneg_left (h.commonTail_bound p hp t htA) hC).trans
      (hb t ((le_max_left _ _).trans ht)).le
  have hdet := response_period_error_of_inverse_bounds hUV (W p) (F p) x htA
    (h.restoration p hp t htA) (h.restoration p hp s hsA) hFt hFs
    (hFt.trans hsmall) (hFs.trans hsmall)
  have hn := norm_nonneg (W p x)
  have hBn := h.finalBound_nonneg
  have hB := h.observation_bound p hp x hx
  have hturn := hUV.epsTurn_nonneg t htA
  have he : 0 ≤ e := add_nonneg (hUV.epsOsc_nonneg t htA) (hUV.epsRem_nonneg t htA)
  have heps : 0 ≤ (d p).epsUV t := add_nonneg he hturn
  have hbracket : h.inverseConstant * e + h.inverseConstant * e + (d p).epsTurn t / 2 ≤
      2 * h.inverseConstant * (d p).epsUV t := by
    change _ ≤ 2 * h.inverseConstant * (e + (d p).epsTurn t)
    have hbturn := mul_le_mul_of_nonneg_right h.inverseConstant_ge_one hturn
    nlinarith
  have hbSq := pow_le_pow_left₀ hn hB 2
  have hmain : |flowResponse (W p) x s - flowResponse (W p) x t| ≤
      (8 * h.inverseConstant * h.finalBound ^ 2) * (d p).epsUV t := by
    apply hdet.trans
    calc
      _ ≤ (4 * h.finalBound ^ 2) * (2 * h.inverseConstant * (d p).epsUV t) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hbSq (by norm_num)) hbracket
          (by positivity) (by positivity)
      _ = _ := by ring
  have bounded (u : ℝ) (hu : h.lowerScale ≤ u) (hFu : ‖(F p u)⁻¹ - 1‖ ≤ 1) :
      |flowResponse (W p) x u| ≤ 4 * h.finalBound ^ 2 := by
    have hnQ := preparationReducedFlow_norm (d p) (W p) (F p) x u hFu
    have hbQ := (systemBlock_opNorm_le _).trans
      (hnQ.trans (mul_le_mul_of_nonneg_left hB (by norm_num)))
    have hd := (abs_det_le_opNorm_sq _).trans (pow_le_pow_left₀ (norm_nonneg _) hbQ 2)
    rw [preparationReducedFlow_systemDet (d p) (W p) (F p) x u (h.restoration p hp u hu)] at hd
    calc
      _ ≤ (2 * h.finalBound) ^ 2 := hd
      _ = _ := by ring
  exact ⟨hmain, bounded t htA (hFt.trans hsmall), bounded s hsA (hFs.trans hsmall)⟩

/-- Common constants for the response and noise determinant on the whole family. -/
theorem uniform_fixed_environment_periodicity {P : Type*} {K : Set P} {I : Set ℝ}
    {d : P → UVKernelData} {W F : P → ℝ → Mat4} {VE : P → Mat2}
    (h : UniformUVHypotheses K I d W F VE) :
    ∃ C b : ℝ, 0 ≤ C ∧ 0 < b ∧ ∀ p ∈ K, ∀ x ∈ I, ∀ t ≥ b,
      |flowResponse (W p) x (periodShift (d p).rInf t) - flowResponse (W p) x t| +
        |Matrix.det (flowNoise (W p) (VE p) x (periodShift (d p).rInf t)) -
          Matrix.det (flowNoise (W p) (VE p) x t)| ≤ C * (d p).epsUV t := by
  obtain ⟨b, hb, _hba, hresponse⟩ := uniform_response_periodicity h
  let D := 8 * h.inverseConstant * h.finalBound ^ 2
  let E := 2 * h.environmentDetBound * (1 + 4 * h.finalBound ^ 2)
  have hC : 0 ≤ h.inverseConstant := by linarith [h.inverseConstant_ge_one]
  have hE := h.environmentDetBound_nonneg
  refine ⟨(1 + E) * D, b, by dsimp [E, D]; positivity, hb, ?_⟩
  intro p hp x hx t ht
  have hUV := h.kernels p hp
  have ht0 : 0 < t := hb.trans_le ht
  have hs0 := ht0.trans_le (periodShift_ge hUV.rInf_ne_zero ht0.le)
  have hxt := h.symplectic p hp x (h.observation_positive x hx)
  have hSt := paperSymplectic_mul hxt (paperSymplectic_inverse (h.symplectic p hp t ht0))
  have hSs := paperSymplectic_mul hxt (paperSymplectic_inverse (h.symplectic p hp _ hs0))
  have hr := hresponse p hp x hx t ht
  have hy := (paper_dilation_noise_difference_bounds hSt hSs (h.environment_psd p hp) hr.2.1 hr.2.2).1
  have hcoef : 2 * Matrix.det (VE p) * (1 + 4 * h.finalBound ^ 2) ≤ E := by
    dsimp [E]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (h.environment_det_bound p hp) (by norm_num)) (by positivity)
  have hy' := hy.trans (mul_le_mul_of_nonneg_right hcoef
    (abs_nonneg (flowResponse (W p) x (periodShift (d p).rInf t) - flowResponse (W p) x t)))
  have hlast := mul_le_mul_of_nonneg_left hr.1 (show 0 ≤ 1 + E by dsimp [E]; positivity)
  have hnoise : |Matrix.det (flowNoise (W p) (VE p) x (periodShift (d p).rInf t)) -
      Matrix.det (flowNoise (W p) (VE p) x t)| ≤
      E * |flowResponse (W p) x (periodShift (d p).rInf t) - flowResponse (W p) x t| := hy'
  calc
    _ ≤ (1 + E) * |flowResponse (W p) x (periodShift (d p).rInf t) - flowResponse (W p) x t| := by
      linarith [hnoise]
    _ ≤ (1 + E) * (D * (d p).epsUV t) := hlast
    _ = _ := by ring

end Inflation

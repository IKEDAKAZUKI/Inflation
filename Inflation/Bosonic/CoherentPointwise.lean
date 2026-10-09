import Inflation.Bosonic.CoherentAnalysis
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! The L2 analysis representative is the original normalized coherent overlap.
Identification on arbitrary Fock vectors uses a convergent synthesis sequence
and an almost-everywhere convergent L2 subsequence. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open MeasureTheory InnerProductSpace Filter Topology
open scoped ENNReal

def normalizedCoherent (z : ℂ) : FockSpace ℕ := displacement z (ket 0)

@[simp] theorem normalized_coherent_norm (z : ℂ) : ‖normalizedCoherent z‖ = 1 := by
  simp [normalizedCoherent,displacement_norm]

lemma normalized_coherent_continuous : Continuous normalizedCoherent :=
  displacement_strongly_continuous (ket 0)

def coherentCoefficient (p : ℝ × ℝ) : FockSpace ℕ →L[ℂ] ℂ :=
  (Real.sqrt Real.pi : ℂ)⁻¹ • innerSL ℂ (normalizedCoherent (planeAmplitude p))

lemma coherent_coefficient_exponential (p : ℝ × ℝ) (z : ℂ) :
    coherentCoefficient p (exponentialVector z) = coherentAnalysisKernel z p := by
  let a := planeAmplitude p
  have hsq : star a*a = ((‖a‖^2 : ℝ):ℂ) := by
    apply Complex.ext <;> simp [Complex.sq_norm,Complex.normSq_apply,Complex.star_def] <;> ring
  have hm : displacementMultiplier a 0 = Complex.exp ((-‖a‖^2/2 : ℝ):ℂ) := by
    simp only [displacementMultiplier,mul_zero,sub_zero,neg_mul,hsq]
    congr 1
    push_cast
    ring
  change (Real.sqrt Real.pi : ℂ)⁻¹ * inner ℂ (normalizedCoherent a)
    (exponentialVector z) = coherentAnalysisKernel z p
  simp only [normalizedCoherent,displacement_vacuum,hm,inner_smul_left,
    ← Complex.exp_conj,Complex.conj_ofReal,exponential_vector_inner]
  simp only [coherentAnalysisKernel,planeGaussian,zero_mul,zero_add,add_zero]
  rw [← Complex.exp_add]
  congr 2
  change ((-‖a‖^2/2 : ℝ):ℂ)+star a*z = -((1/2:ℝ):ℂ)*star a*a+z*star a
  push_cast at hsq ⊢
  linear_combination (1/2:ℂ)*hsq

lemma coherent_coefficient_continuous (x : FockSpace ℕ) :
    Continuous (fun p : ℝ × ℝ => coherentCoefficient p x) := by
  change Continuous (fun p => (Real.sqrt Real.pi : ℂ)⁻¹ * inner ℂ (normalizedCoherent (planeAmplitude p)) x)
  exact ((normalized_coherent_continuous.comp plane_amplitude_continuous).inner continuous_const).const_mul _

lemma coherent_analysis_synthesis_ae (a : ℂ →₀ ℂ) :
    (coherentAnalysis (exponentialSynthesis a) : ℝ × ℝ → ℂ) =ᵐ[volume]
      fun p => coherentCoefficient p (exponentialSynthesis a) := by
  rw [coherent_analysis_synthesis]
  have hall : ∀ᵐ p : ℝ × ℝ ∂volume, ∀ z ∈ a.support,
      (a z • coherentKernelL2 z : CoherentL2) p = a z*coherentAnalysisKernel z p := by
    apply (Filter.eventually_all_finset a.support).mpr
    intro z _
    filter_upwards [Lp.coeFn_smul (a z) (coherentKernelL2 z),coherent_kernel_L2_ae z] with p hs hz
    simp only [Pi.smul_apply,smul_eq_mul] at hs
    rw [hs,hz]
  filter_upwards [Lp.coeFn_fun_finsetSum a.support (fun z => a z • coherentKernelL2 z),hall] with p hs hallp
  change (∑ z ∈ a.support, a z • coherentKernelL2 z : CoherentL2) p = _
  rw [hs]
  simp only [exponentialSynthesis,Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul,
    smul_eq_mul,coherent_coefficient_exponential]
  exact Finset.sum_congr rfl (fun z hz => hallp z hz)

/-- Every original Fock input has the expected coherent-overlap representative. -/
theorem coherent_analysis_pointwise (x : FockSpace ℕ) :
    (coherentAnalysis x : ℝ × ℝ → ℂ) =ᵐ[volume] fun p => coherentCoefficient p x := by
  obtain ⟨v,hv,ht⟩ := mem_closure_iff_seq_limit.mp (exponential_synthesis_dense x)
  choose a ha using hv
  have hseq : Tendsto (fun n : ℕ => exponentialSynthesis (a n)) atTop (𝓝 x) := by
    simpa only [ha] using ht
  have hJ := (coherentAnalysis.continuous.tendsto x).comp hseq
  obtain ⟨ns,hns,hlim⟩ := (tendstoInMeasure_of_tendsto_Lp hJ).exists_seq_tendsto_ae
  have hall : ∀ᵐ p : ℝ × ℝ ∂volume, ∀ n : ℕ,
      coherentAnalysis (exponentialSynthesis (a n)) p = coherentCoefficient p (exponentialSynthesis (a n)) :=
    ae_all_iff.mpr (fun n => coherent_analysis_synthesis_ae (a n))
  filter_upwards [hlim,hall] with p hp he
  have hc := ((coherentCoefficient p).continuous.tendsto x).comp (hseq.comp hns.tendsto_atTop)
  have hc' : Tendsto (fun k => coherentAnalysis (exponentialSynthesis (a (ns k))) p)
      atTop (𝓝 (coherentCoefficient p x)) := by
    simpa only [he,Function.comp_def] using hc
  exact tendsto_nhds_unique hp hc'

/-- The same pointwise overlap is square-integrable for arbitrary input vectors. -/
theorem coherent_coefficient_memLp (x : FockSpace ℕ) :
    MemLp (fun p : ℝ × ℝ => coherentCoefficient p x) 2 (volume : Measure (ℝ × ℝ)) :=
  (Lp.memLp (coherentAnalysis x)).ae_eq (coherent_analysis_pointwise x)

end Inflation.Bosonic

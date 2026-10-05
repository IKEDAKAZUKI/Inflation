import Mukanov.Bosonic.CoherentAnalysisKernel

/-! Coherent analysis into the L2 space of the complete real plane.
Extension uses the original exponential-vector Gram kernel and totality. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mukanov.Bosonic
open MeasureTheory InnerProductSpace Filter Topology
open scoped ENNReal

abbrev CoherentL2 := MeasureTheory.Lp ℂ 2 (volume : Measure (ℝ × ℝ))

def coherentKernelL2 (z : ℂ) : CoherentL2 :=
  (coherent_analysis_kernel_memLp z).toLp (coherentAnalysisKernel z)

lemma coherent_kernel_L2_ae (z : ℂ) :
    (coherentKernelL2 z : ℝ × ℝ → ℂ) =ᵐ[volume] coherentAnalysisKernel z :=
  (coherent_analysis_kernel_memLp z).coeFn_toLp

lemma coherent_kernel_L2_gram (w z : ℂ) :
    inner ℂ (coherentKernelL2 w) (coherentKernelL2 z) =
      inner ℂ (exponentialVector w) (exponentialVector z) := by
  rw [MeasureTheory.L2.inner_def]
  calc
    _ = ∫ p : ℝ × ℝ, star (coherentAnalysisKernel w p)*coherentAnalysisKernel z p := by
      apply integral_congr_ae
      filter_upwards [coherent_kernel_L2_ae w,coherent_kernel_L2_ae z] with p hw hz
      rw [hw,hz]
      simp [RCLike.inner_apply,mul_comm]
    _ = _ := coherent_analysis_kernel_gram w z

def coherentAnalysisSynthesis : (ℂ →₀ ℂ) →ₗ[ℂ] CoherentL2 :=
  Finsupp.linearCombination ℂ coherentKernelL2

lemma coherent_analysis_synthesis_inner (a b : ℂ →₀ ℂ) :
    inner ℂ (coherentAnalysisSynthesis a) (coherentAnalysisSynthesis b) =
      inner ℂ (exponentialSynthesis a) (exponentialSynthesis b) := by
  simp only [coherentAnalysisSynthesis,exponentialSynthesis,
    Finsupp.linearCombination_apply,Finsupp.sum,sum_inner,inner_sum,
    inner_smul_left,inner_smul_right,coherent_kernel_L2_gram]

lemma coherent_analysis_synthesis_norm (a : ℂ →₀ ℂ) :
    ‖coherentAnalysisSynthesis a‖ = ‖exponentialSynthesis a‖ := by
  rw [@norm_eq_sqrt_re_inner ℂ,@norm_eq_sqrt_re_inner ℂ,
    coherent_analysis_synthesis_inner]

def coherentAnalysis : FockSpace ℕ →L[ℂ] CoherentL2 :=
  coherentAnalysisSynthesis.extendOfNorm exponentialSynthesis

lemma coherent_analysis_synthesis (a : ℂ →₀ ℂ) :
    coherentAnalysis (exponentialSynthesis a) = coherentAnalysisSynthesis a :=
  LinearMap.extendOfNorm_eq (f:=coherentAnalysisSynthesis) exponential_synthesis_dense
    ⟨1,fun b => by rw [one_mul,coherent_analysis_synthesis_norm]⟩ a

@[simp] theorem coherent_analysis_exponential (z : ℂ) :
    coherentAnalysis (exponentialVector z) = coherentKernelL2 z := by
  simpa [coherentAnalysisSynthesis,exponentialSynthesis] using
    coherent_analysis_synthesis (Finsupp.single z 1)

theorem coherent_analysis_norm (x : FockSpace ℕ) : ‖coherentAnalysis x‖ = ‖x‖ := by
  refine exponential_synthesis_dense.induction_on x
    (isClosed_eq (coherentAnalysis.continuous.norm) continuous_norm) ?_
  intro a
  rw [coherent_analysis_synthesis,coherent_analysis_synthesis_norm]

def coherentAnalysisIsometry : FockSpace ℕ →ₗᵢ[ℂ] CoherentL2 where
  toLinearMap := coherentAnalysis.toLinearMap
  norm_map' := coherent_analysis_norm

theorem coherent_analysis_adjoint_identity :
    coherentAnalysis.adjoint.comp coherentAnalysis = ContinuousLinearMap.id ℂ (FockSpace ℕ) :=
  (ContinuousLinearMap.norm_map_iff_adjoint_comp_self coherentAnalysis).mp coherent_analysis_norm

end Mukanov.Bosonic

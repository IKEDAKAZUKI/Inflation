import Inflation.Bosonic.PositionKernel

/-! Position analysis into L2 of the real position coordinate.
Extension uses the original exponential-vector Gram kernel and totality. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open MeasureTheory InnerProductSpace Filter Topology
open scoped ENNReal

abbrev PositionL2 := MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)

def positionKernelL2 (z : ℂ) : PositionL2 :=
  (position_kernel_memLp z).toLp (positionKernel z)

lemma position_kernel_L2_ae (z : ℂ) :
    (positionKernelL2 z : ℝ → ℂ) =ᵐ[volume] positionKernel z :=
  (position_kernel_memLp z).coeFn_toLp

lemma position_kernel_L2_gram (w z : ℂ) :
    inner ℂ (positionKernelL2 w) (positionKernelL2 z) =
      inner ℂ (exponentialVector w) (exponentialVector z) := by
  rw [MeasureTheory.L2.inner_def]
  calc
    _ = ∫ p : ℝ, star (positionKernel w p)*positionKernel z p := by
      apply integral_congr_ae
      filter_upwards [position_kernel_L2_ae w,position_kernel_L2_ae z] with p hw hz
      rw [hw,hz]
      simp [RCLike.inner_apply,mul_comm]
    _ = _ := position_kernel_gram w z

def positionAnalysisSynthesis : (ℂ →₀ ℂ) →ₗ[ℂ] PositionL2 :=
  Finsupp.linearCombination ℂ positionKernelL2

lemma position_analysis_synthesis_inner (a b : ℂ →₀ ℂ) :
    inner ℂ (positionAnalysisSynthesis a) (positionAnalysisSynthesis b) =
      inner ℂ (exponentialSynthesis a) (exponentialSynthesis b) := by
  simp only [positionAnalysisSynthesis,exponentialSynthesis,
    Finsupp.linearCombination_apply,Finsupp.sum,sum_inner,inner_sum,
    inner_smul_left,inner_smul_right,position_kernel_L2_gram]

lemma position_analysis_synthesis_norm (a : ℂ →₀ ℂ) :
    ‖positionAnalysisSynthesis a‖ = ‖exponentialSynthesis a‖ := by
  rw [@norm_eq_sqrt_re_inner ℂ,@norm_eq_sqrt_re_inner ℂ,
    position_analysis_synthesis_inner]

def positionAnalysis : FockSpace ℕ →L[ℂ] PositionL2 :=
  positionAnalysisSynthesis.extendOfNorm exponentialSynthesis

lemma position_analysis_synthesis (a : ℂ →₀ ℂ) :
    positionAnalysis (exponentialSynthesis a) = positionAnalysisSynthesis a :=
  LinearMap.extendOfNorm_eq (f:=positionAnalysisSynthesis) exponential_synthesis_dense
    ⟨1,fun b => by rw [one_mul,position_analysis_synthesis_norm]⟩ a

@[simp] theorem position_analysis_exponential (z : ℂ) :
    positionAnalysis (exponentialVector z) = positionKernelL2 z := by
  simpa [positionAnalysisSynthesis,exponentialSynthesis] using
    position_analysis_synthesis (Finsupp.single z 1)

theorem position_analysis_norm (x : FockSpace ℕ) : ‖positionAnalysis x‖ = ‖x‖ := by
  refine exponential_synthesis_dense.induction_on x
    (isClosed_eq (positionAnalysis.continuous.norm) continuous_norm) ?_
  intro a
  rw [position_analysis_synthesis,position_analysis_synthesis_norm]

def positionAnalysisIsometry : FockSpace ℕ →ₗᵢ[ℂ] PositionL2 where
  toLinearMap := positionAnalysis.toLinearMap
  norm_map' := position_analysis_norm

theorem position_analysis_adjoint_identity :
    positionAnalysis.adjoint.comp positionAnalysis = ContinuousLinearMap.id ℂ (FockSpace ℕ) :=
  (ContinuousLinearMap.norm_map_iff_adjoint_comp_self positionAnalysis).mp position_analysis_norm

end Inflation.Bosonic

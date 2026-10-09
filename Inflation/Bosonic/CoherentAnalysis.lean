import Inflation.Bosonic.WeylGaussianIntegral
import Mathlib.MeasureTheory.Function.L2Space

section


/-! Normalized coherent analysis on the original real coordinate plane.
The scalar Gaussian integral is established before measurement effects. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open MeasureTheory InnerProductSpace
open scoped ENNReal

def coherentAnalysisKernel (z : ℂ) (p : ℝ × ℝ) : ℂ :=
  (Real.sqrt Real.pi : ℂ)⁻¹ * planeGaussian (1/2) 0 z 0 p

lemma coherent_analysis_kernel_continuous (z : ℂ) : Continuous (coherentAnalysisKernel z) :=
  (plane_gaussian_continuous (1/2) 0 z 0).const_mul _

lemma plane_gaussian_star (b : ℝ) (u v d : ℂ) (p : ℝ × ℝ) :
    star (planeGaussian b u v d p) = planeGaussian b (star v) (star u) (star d) p := by
  simp only [planeGaussian, Complex.star_def, ← Complex.exp_conj,
    map_add, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_conj]
  congr 1
  ring

lemma coherent_analysis_kernel_product (w z : ℂ) (p : ℝ × ℝ) :
    star (coherentAnalysisKernel w p) * coherentAnalysisKernel z p =
      (Real.pi : ℂ)⁻¹ * planeGaussian 1 (star w) z 0 p := by
  have hs : (Real.sqrt Real.pi : ℂ)^2 = (Real.pi : ℂ) := by
    exact_mod_cast Real.sq_sqrt Real.pi_pos.le
  simp only [coherentAnalysisKernel, star_mul, star_inv₀, plane_gaussian_star,
    star_zero, starRingEnd_apply, Complex.conj_ofReal]
  have hstar : star (Real.sqrt Real.pi : ℂ) = (Real.sqrt Real.pi : ℂ) := by simp
  rw [hstar]
  have hp : planeGaussian (1/2) (star w) 0 0 p * planeGaussian (1/2) 0 z 0 p =
      planeGaussian 1 (star w) z 0 p := by
    simp only [planeGaussian,zero_mul,zero_add,add_zero,← Complex.exp_add]
    congr 1
    push_cast
    ring
  calc
    _ = ((Real.sqrt Real.pi : ℂ)^2)⁻¹ *
        (planeGaussian (1/2) (star w) 0 0 p * planeGaussian (1/2) 0 z 0 p) := by ring
    _ = _ := by rw [hp,hs]

lemma coherent_analysis_kernel_square (z : ℂ) (p : ℝ × ℝ) :
    ‖coherentAnalysisKernel z p‖^2 =
      ((Real.pi : ℂ)⁻¹ * planeGaussian 1 (star z) z 0 p).re := by
  rw [← coherent_analysis_kernel_product]
  simp [Complex.sq_norm, Complex.normSq_apply, Complex.star_def]

theorem coherent_analysis_kernel_memLp (z : ℂ) :
    MemLp (coherentAnalysisKernel z) 2 (volume : Measure (ℝ × ℝ)) := by
  apply (memLp_two_iff_integrable_sq_norm
    (coherent_analysis_kernel_continuous z).aestronglyMeasurable).mpr
  simp_rw [coherent_analysis_kernel_square]
  exact ((plane_gaussian_integrable 1 (by norm_num) (star z) z 0).const_mul _).re

theorem coherent_analysis_kernel_gram (w z : ℂ) :
    (∫ p : ℝ × ℝ, star (coherentAnalysisKernel w p)*coherentAnalysisKernel z p) =
      inner ℂ (exponentialVector w) (exponentialVector z) := by
  simp_rw [coherent_analysis_kernel_product]
  rw [integral_const_mul, plane_gaussian_integral 1 (by norm_num)]
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  simp [exponential_vector_inner, hp]

end Inflation.Bosonic

end

end

section


/-! Coherent analysis into the L2 space of the complete real plane.
Extension uses the original exponential-vector Gram kernel and totality. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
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

end Inflation.Bosonic

end

end

import Inflation.Bosonic.PositionAnalysis
import Inflation.Bosonic.RealFourierUniqueness

/-! Surjectivity of the original oscillator position analysis.
Fourier uniqueness proves totality in the complete real-line L2 space. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open MeasureTheory InnerProductSpace Filter Topology FourierTransform
open scoped ENNReal FourierTransform

lemma position_kernel_nonzero (z : ℂ) (q : ℝ) : positionKernel z q ≠ 0 :=
  mul_ne_zero (by exact_mod_cast position_normalization_positive.ne') (Complex.exp_ne_zero _)

lemma position_kernel_imaginary (t q : ℝ) :
    positionKernel ((t:ℂ)*Complex.I/(Real.sqrt 2:ℂ)) q =
      Complex.exp (((t^2/4:ℝ):ℂ)) *
        (Complex.exp (((t*q:ℝ):ℂ)*Complex.I) * positionKernel 0 q) := by
  have hu : (Real.sqrt 2:ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)).ne'
  have hs : (Real.sqrt 2:ℂ)^2=2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have he : -(q:ℂ)^2/2+(Real.sqrt 2:ℂ)*((t:ℂ)*Complex.I/(Real.sqrt 2:ℂ))*(q:ℂ) -
      ((t:ℂ)*Complex.I/(Real.sqrt 2:ℂ))^2/2 =
      (t:ℂ)^2/4+(t:ℂ)*(q:ℂ)*Complex.I-(q:ℂ)^2/2 := by
    field_simp
    ring_nf
    simp only [Complex.I_sq,hs]
    ring
  simp only [positionKernel,mul_zero,zero_mul,zero_pow (by norm_num : (2:ℕ)≠0),
    zero_div,add_zero,sub_zero,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_ofNat,
    Complex.ofReal_mul]
  rw [he]
  simp only [sub_eq_add_neg,Complex.exp_add]
  ring_nf

lemma position_kernel_pairing (f : PositionL2) (z : ℂ) :
    inner ℂ f (positionKernelL2 z) = ∫ q : ℝ, star (f q)*positionKernel z q := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [position_kernel_L2_ae z] with q hq
  rw [hq]
  simp [RCLike.inner_apply,mul_comm]

lemma position_kernel_weight_integrable (f : PositionL2) :
    Integrable (fun q : ℝ => star (f q)*positionKernel 0 q) := by
  apply (MeasureTheory.L2.integrable_inner f (positionKernelL2 0)).congr
  filter_upwards [position_kernel_L2_ae 0] with q hq
  rw [hq]
  simp [RCLike.inner_apply,mul_comm]

/-- The real-line Gaussian kernels are total, without a continuity assumption on f. -/
theorem position_kernel_total (f : PositionL2)
    (hf : ∀ z : ℂ, inner ℂ f (positionKernelL2 z)=0) : f=0 := by
  let h : ℝ → ℂ := fun q => star (f q)*positionKernel 0 q
  have hi : Integrable h := position_kernel_weight_integrable f
  have hphase (t : ℝ) :
      (∫ q : ℝ, Complex.exp (((t*q:ℝ):ℂ)*Complex.I)*h q)=0 := by
    have hz := hf ((t:ℂ)*Complex.I/(Real.sqrt 2:ℂ))
    rw [position_kernel_pairing] at hz
    have he : (fun q : ℝ => star (f q)*positionKernel ((t:ℂ)*Complex.I/(Real.sqrt 2:ℂ)) q) =
        fun q => Complex.exp (((t^2/4:ℝ):ℂ))*(Complex.exp (((t*q:ℝ):ℂ)*Complex.I)*h q) := by
      funext q
      rw [position_kernel_imaginary]
      dsimp only [h]
      ring
    rw [he,integral_const_mul] at hz
    exact (mul_eq_zero.mp hz).resolve_left (Complex.exp_ne_zero _)
  have hF (w : ℝ) : 𝓕 h w=0 := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    simp only [smul_eq_mul]
    calc
      _ = ∫ q : ℝ, Complex.exp ((((-2*Real.pi*w)*q:ℝ):ℂ)*Complex.I)*h q := by
        apply integral_congr_ae
        filter_upwards [] with q
        congr 2
        push_cast
        ring
      _ = 0 := hphase (-2*Real.pi*w)
  have hz := real_integrable_fourier_zero h hi hF
  rw [Lp.eq_zero_iff_ae_eq_zero]
  filter_upwards [hz] with q hq
  have hs : star (f q)=0 := (mul_eq_zero.mp hq).resolve_right (position_kernel_nonzero 0 q)
  simpa using hs

/-- Completeness supplies the other inverse identity, separately from isometry. -/
theorem position_analysis_coisometry :
    positionAnalysis.comp positionAnalysis.adjoint = ContinuousLinearMap.id ℂ PositionL2 := by
  apply ContinuousLinearMap.ext
  intro f
  have hz : f-positionAnalysis (positionAnalysis.adjoint f)=0 := by
    apply position_kernel_total
    intro z
    rw [inner_sub_left,← position_analysis_exponential]
    have h1 : inner ℂ f (positionAnalysis (exponentialVector z)) =
        inner ℂ (positionAnalysis.adjoint f) (exponentialVector z) :=
      (positionAnalysis.adjoint_inner_left (exponentialVector z) f).symm
    have h2 := positionAnalysisIsometry.inner_map_map (positionAnalysis.adjoint f) (exponentialVector z)
    change inner ℂ (positionAnalysis (positionAnalysis.adjoint f))
      (positionAnalysis (exponentialVector z)) = _ at h2
    rw [h1,h2,sub_self]
  exact (sub_eq_zero.mp hz).symm

theorem position_analysis_surjective : Function.Surjective positionAnalysis := by
  intro f
  refine ⟨positionAnalysis.adjoint f,?_⟩
  exact congrArg (fun L : PositionL2 →L[ℂ] PositionL2 => L f) position_analysis_coisometry

def positionUnitary : FockSpace ℕ ≃ₗᵢ[ℂ] PositionL2 :=
  LinearIsometryEquiv.ofSurjective positionAnalysisIsometry position_analysis_surjective

@[simp] theorem position_unitary_apply (x : FockSpace ℕ) : positionUnitary x=positionAnalysis x := rfl

end Inflation.Bosonic

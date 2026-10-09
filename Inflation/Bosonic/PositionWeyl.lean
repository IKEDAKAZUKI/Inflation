import Inflation.Bosonic.PositionPVM
import Inflation.Bosonic.Weyl

/-! The sharp PVM's Fourier operators are the original position Weyl group.
The oscillator quadrature and displacement signs remain those of the manuscript. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open MeasureTheory InnerProductSpace Filter Topology
open scoped ENNReal

def positionWeylParameter (t : ℝ) : WeylSpace := WithLp.toLp 2 ![t,0]

def positionPhase (t q : ℝ) : ℂ := Complex.exp (((t*q:ℝ):ℂ)*Complex.I)

lemma position_phase_continuous (t : ℝ) : Continuous (positionPhase t) := by
  unfold positionPhase
  fun_prop

lemma position_phase_norm (t q : ℝ) : ‖positionPhase t q‖=1 := by
  rw [positionPhase,Complex.norm_exp]
  simp

lemma position_weyl_amplitude (t : ℝ) :
    weylAmplitude (positionWeylParameter t)=(t:ℂ)*Complex.I/(Real.sqrt 2:ℂ) := by
  simp [weylAmplitude,positionWeylParameter]
  ring

lemma imaginary_displacement_position_kernel (a z : ℂ) (ha : star a = -a) (q : ℝ) :
    displacementMultiplier a z * positionKernel (z+a) q =
      Complex.exp ((Real.sqrt 2:ℂ)*a*(q:ℂ))*positionKernel z q := by
  simp only [displacementMultiplier,positionKernel,ha]
  calc
    _ = (positionNormalization:ℂ)*Complex.exp
        (-(-a)*a/2-(-a)*z + (-(q:ℂ)^2/2+(Real.sqrt 2:ℂ)*(z+a)*(q:ℂ)-(z+a)^2/2)) := by
      rw [Complex.exp_add]
      ring
    _ = _ := by
      rw [mul_left_comm,← Complex.exp_add]
      congr 2
      ring

lemma position_kernel_modulation (t : ℝ) (z : ℂ) (q : ℝ) :
    displacementMultiplier ((t:ℂ)*Complex.I/(Real.sqrt 2:ℂ)) z *
      positionKernel (z+(t:ℂ)*Complex.I/(Real.sqrt 2:ℂ)) q =
      positionPhase t q * positionKernel z q := by
  have ha : star ((t:ℂ)*Complex.I/(Real.sqrt 2:ℂ)) = -((t:ℂ)*Complex.I/(Real.sqrt 2:ℂ)) := by
    simp [Complex.star_def,neg_div]
  rw [imaginary_displacement_position_kernel _ _ ha]
  have hu : (Real.sqrt 2:ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)).ne'
  have he : (Real.sqrt 2:ℂ)*((t:ℂ)*Complex.I/(Real.sqrt 2:ℂ))*(q:ℂ)=((t*q:ℝ):ℂ)*Complex.I := by
    push_cast
    field_simp
  rw [he]
  rfl

lemma position_analysis_weyl_exponential (t : ℝ) (z : ℂ) :
    positionAnalysis (weyl (positionWeylParameter t) (exponentialVector z)) =
      realMultiplier (positionPhase t) (position_phase_continuous t).aestronglyMeasurable
        1 (fun q => (position_phase_norm t q).le) (positionAnalysis (exponentialVector z)) := by
  rw [weyl,position_weyl_amplitude,displacement_exponential]
  simp only [displacedExponential,map_smul,position_analysis_exponential]
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul
      (displacementMultiplier ((t:ℂ)*Complex.I/(Real.sqrt 2:ℂ)) z)
      (positionKernelL2 (z+(t:ℂ)*Complex.I/(Real.sqrt 2:ℂ))),
    position_kernel_L2_ae (z+(t:ℂ)*Complex.I/(Real.sqrt 2:ℂ)),
    position_kernel_L2_ae z,
    real_multiplier_ae (positionPhase t) (position_phase_continuous t).aestronglyMeasurable
      1 (fun q => (position_phase_norm t q).le) (positionKernelL2 z)] with q hs h1 h2 hm
  simp only [Pi.smul_apply,smul_eq_mul] at hs hm
  rw [hs,h1,hm,h2]
  exact position_kernel_modulation t z q

/-- The original Weyl group is multiplication by exp(i t q) under the onto position map. -/
theorem position_weyl_intertwining (t : ℝ) :
    positionAnalysis.comp (weyl (positionWeylParameter t)) =
      (realMultiplier (positionPhase t) (position_phase_continuous t).aestronglyMeasurable
        1 (fun q => (position_phase_norm t q).le)).comp positionAnalysis := by
  apply ContinuousLinearMap.ext
  intro x
  refine exponential_synthesis_dense.induction_on x
    (isClosed_eq (positionAnalysis.continuous.comp (weyl _).continuous)
      ((realMultiplier (positionPhase t) (position_phase_continuous t).aestronglyMeasurable 1 (fun q => (position_phase_norm t q).le)).continuous.comp positionAnalysis.continuous)) ?_
  intro a
  simp only [exponentialSynthesis,Finsupp.linearCombination_apply,Finsupp.sum,
    ContinuousLinearMap.comp_apply,map_sum,map_smul,position_analysis_weyl_exponential]

theorem position_pvm_fourier (t : ℝ) :
    positionSpectralIntegral (positionPhase t) (position_phase_continuous t).aestronglyMeasurable
      1 (fun q => (position_phase_norm t q).le) = weyl (positionWeylParameter t) := by
  apply ContinuousLinearMap.ext
  intro x
  have h := congrArg (fun L : FockSpace ℕ →L[ℂ] PositionL2 => L x) (position_weyl_intertwining t)
  change positionAnalysis (weyl (positionWeylParameter t) x) =
    realMultiplier (positionPhase t) (position_phase_continuous t).aestronglyMeasurable 1 (fun q => (position_phase_norm t q).le) (positionAnalysis x) at h
  change positionAnalysis.adjoint (realMultiplier (positionPhase t) (position_phase_continuous t).aestronglyMeasurable 1 (fun q => (position_phase_norm t q).le) (positionAnalysis x)) = _
  rw [← h]
  exact congrArg (fun L : FockOperator ℕ => L (weyl (positionWeylParameter t) x)) position_analysis_adjoint_identity

/-- The original sharp measurement has zero additional Fourier noise. -/
theorem position_fourier_pairing (t : ℝ) (x y : FockSpace ℕ) :
    (∫ q : ℝ, positionPhase t q * inner ℂ (positionAnalysis x q) (positionAnalysis y q)) =
      inner ℂ x (weyl (positionWeylParameter t) y) := by
  rw [← position_spectral_pairing (positionPhase t) (position_phase_continuous t).aestronglyMeasurable
    1 (fun q => (position_phase_norm t q).le),position_pvm_fourier]

end Inflation.Bosonic

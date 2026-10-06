import Mukanov.Bosonic.SignedGaussianKernel
import Mukanov.Bosonic.JointCharacteristic

/-! Characteristic function of the SAME signed infinite spectral operator.
The trace-class coherent resolution and a convergent plane integral retain
all nu > 0, including negative odd-number eigenvalues. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mukanov.Bosonic
open InnerProductSpace FockTraceClass MeasureTheory

lemma signed_gaussian_variance_ratio (nu : ℝ) (hn : 0 < nu) :
    1/2+signedGaussianRatio nu/(1-signedGaussianRatio nu)=nu := by
  rw [← signed_gaussian_prefactor nu hn]
  unfold signedGaussianRatio
  have hd : 2*nu+1 ≠ 0 := ne_of_gt (by linarith)
  field_simp
  ring

lemma signed_gaussian_outcome_kernel (nu : ℝ) (hn : 0 < nu) (a : ℂ) (p : ℝ × ℝ) :
    coherentOutcomeWeight p (signedGaussianDisplaced nu hn a) =
      (((1-signedGaussianRatio nu : ℝ):ℂ)/(Real.pi : ℂ)) *
        planeGaussian (1-signedGaussianRatio nu) (-star a) ((signedGaussianRatio nu : ℂ)*a)
          (-star a*a/2) p := by
  rw [coherent_weight_operator_pairing,signed_gaussian_displaced_coherent_diagonal nu hn a]
  unfold planeGaussian
  rw [← mul_assoc]
  congr 1
  · ring
  · congr 1
    ring

/-- Full signed-operator trace pairing, computed using an absolutely integrable
coherent kernel. Neither positivity nor a cut-off spectrum is substituted. -/
theorem signed_gaussian_displacement_characteristic (nu : ℝ) (hn : 0 < nu) (a : ℂ) :
    fockTrace (signedGaussianOperator nu * displacement a) =
      Complex.exp ((-nu*‖a‖^2 : ℝ):ℂ) := by
  have hb := signed_gaussian_decay_positive nu hn
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hbc : ((1-signedGaussianRatio nu : ℝ):ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  change trace (signedGaussianDisplaced nu hn a) = _
  rw [← coherent_weight_integral]
  simp_rw [signed_gaussian_outcome_kernel nu hn a]
  rw [integral_const_mul,plane_gaussian_integral _ hb]
  have hf : (((1-signedGaussianRatio nu : ℝ):ℂ)/(Real.pi : ℂ))*
      ((Real.pi : ℂ)/((1-signedGaussianRatio nu : ℝ):ℂ))=1 := by field_simp
  rw [← mul_assoc,hf,one_mul]
  have hv : (1/2 : ℂ)+(signedGaussianRatio nu : ℂ)/((1-signedGaussianRatio nu : ℝ):ℂ)=(nu : ℂ) := by
    have h := congrArg (fun r : ℝ => (r : ℂ)) (signed_gaussian_variance_ratio nu hn)
    push_cast at h
    simpa only [Complex.ofReal_sub,Complex.ofReal_one] using h
  congr 1
  calc
    _ = -((1/2 : ℂ)+(signedGaussianRatio nu : ℂ)/((1-signedGaussianRatio nu : ℝ):ℂ))*(star a*a) := by ring
    _ = -(nu : ℂ)*(star a*a) := by rw [hv]
    _ = _ := by rw [complex_star_mul_norm_square]; push_cast; ring

/-- Original Weyl coordinates and original vacuum convention, every nu > 0. -/
theorem signed_gaussian_weyl_characteristic (nu : ℝ) (hn : 0 < nu) (xi : WeylSpace) :
    fockTrace (signedGaussianOperator nu * weyl xi) =
      Complex.exp ((-nu*‖xi‖^2/2 : ℝ):ℂ) := by
  rw [weyl,signed_gaussian_displacement_characteristic nu hn]
  have hs : ‖weylAmplitude xi‖^2=‖xi‖^2/2 := by
    have h := (complex_star_mul_norm_square (weylAmplitude xi)).symm.trans (weyl_amplitude_square xi)
    exact_mod_cast h
  rw [hs]
  congr 1
  push_cast
  ring

/-- The reference spectrum and the Weyl characterization name one trace-class operator. -/
def signedGaussianTraceClass (nu : ℝ) (hn : 0 < nu) : FockTraceClass ℕ :=
  ⟨signedGaussianOperator nu,(signed_gaussian_operator_trace_norm hn).2.1⟩

theorem signed_gaussian_bounded_pairing (nu : ℝ) (hn : 0 < nu) (xi : WeylSpace) :
    boundedPairing (weyl xi) (signedGaussianTraceClass nu hn) =
      Complex.exp ((-nu*‖xi‖^2/2 : ℝ):ℂ) := by
  rw [bounded_pairing_apply,trace_cyclic]
  exact signed_gaussian_weyl_characteristic nu hn xi

/-- Every trace-class operator with this signed Gaussian characteristic is
identified with the pre-existing number-basis spectral operator. -/
theorem signed_gaussian_characteristic_unique (nu : ℝ) (hn : 0 < nu) (T : FockTraceClass ℕ)
    (hT : ∀ xi : WeylSpace, fockTrace (T.val*weyl xi)=Complex.exp ((-nu*‖xi‖^2/2 : ℝ):ℂ)) :
    T.val=signedGaussianOperator nu := by
  have he : T=signedGaussianTraceClass nu hn := by
    apply actual_weyl_characteristic_injective
    funext xi
    exact (hT xi).trans (signed_gaussian_weyl_characteristic nu hn xi).symm
  exact congrArg Subtype.val he

/-- The genuine alternating-sign branch is trace one with this characteristic
and strictly larger than unit trace norm. -/
theorem signed_gaussian_subvacuum_regression (nu : ℝ) (hn : 0 < nu) (hv : nu < 1/2) :
    fockTrace (signedGaussianOperator nu)=1 ∧
    ¬ 0 ≤ signedGaussianOperator nu ∧
    fockTraceNorm (signedGaussianOperator nu)=1/(2*nu) ∧
    ∀ xi : WeylSpace, fockTrace (signedGaussianOperator nu*weyl xi)=
      Complex.exp ((-nu*‖xi‖^2/2 : ℝ):ℂ) := by
  have ht := signed_gaussian_operator_trace_norm hn
  refine ⟨ht.2.2.1,fun hp => (not_le.mpr hv) ((signed_gaussian_operator_positive_iff hn).mp hp),?_,
    signed_gaussian_weyl_characteristic nu hn⟩
  rw [ht.2.2.2,max_eq_right]
  exact (one_le_div (by positivity)).mpr (by linarith)

end Mukanov.Bosonic

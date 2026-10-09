import Inflation.Bosonic.CoherentMeasurePrepare
import Inflation.Bosonic.CoherentGaussianOutput

/-! A full actual Gaussian measure-and-prepare channel for every real outcome
matrix, including negative determinant and singular classical outcome maps. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open MeasureTheory InnerProductSpace Filter Topology FockTraceClass
open scoped ENNReal ComplexOrder

def coherentGaussianChannel (F : OnePhaseMatrix) : FockChannel ℕ ℕ :=
  coherentMeasurePrepare (linearCoherentOutput F) (linear_coherent_output_continuous F)
    (linear_coherent_output_norm F)

def coherentGaussianNoise (F : OnePhaseMatrix) : OnePhaseMatrix :=
  (1/2:ℝ) • (1 : OnePhaseMatrix) + F*((1/2:ℝ) • (1 : OnePhaseMatrix))*F.transpose

lemma coherent_gaussian_noise_factor (F : OnePhaseMatrix) (xi : WeylSpace) :
    Complex.exp ((-‖xi‖^2/4 : ℝ):ℂ) *
      Complex.exp ((-‖oneWeylPullback F xi‖^2/4 : ℝ):ℂ) =
      Complex.exp ((-oneCovarianceForm (coherentGaussianNoise F) xi/2 : ℝ):ℂ) := by
  rw [← Complex.exp_add,← Complex.ofReal_add]
  simp only [coherentGaussianNoise,one_covariance_form_add,
    one_covariance_form_congruence,one_covariance_form_scalar]
  congr 1
  push_cast
  ring

/-- The original coherent Fourier operator supplies the full complex dyad law. -/
theorem coherent_gaussian_pairing_rank_one (F : OnePhaseMatrix) (xi : WeylSpace)
    (x y : FockSpace ℕ) :
    boundedPairing (weyl xi) ((coherentGaussianChannel F).map (rankOneOp x y)) =
      Complex.exp ((-oneCovarianceForm (coherentGaussianNoise F) xi/2 : ℝ):ℂ) *
        inner ℂ y (weyl (oneWeylPullback F xi) x) := by
  let A := coherentPlaneFrame (linearCoherentOutput F) (linear_coherent_output_continuous F)
    (linear_coherent_output_norm F)
  change boundedPairing (weyl xi) (planeFrameMap A (rankOneOp x y)) = _
  rw [plane_frame_map_rank_one,
    ← (boundedPairing (weyl xi)).integral_comp_comm (plane_frame_rank_one_integrable A x y)]
  simp only [trace_pairing_rank_one_image]
  change (∫ p : ℝ × ℝ, inner ℂ (coherentKraus (linearCoherentOutput F) p y)
    (weyl xi (coherentKraus (linearCoherentOutput F) p x))) = _
  simp only [coherent_kraus_apply,map_smul,inner_smul_left,inner_smul_right]
  calc
    _ = Complex.exp ((-‖xi‖^2/4 : ℝ):ℂ) *
        (∫ p : ℝ × ℝ, star (coherentCoefficient p y) *
          (coherentPhase (weylAmplitude (oneWeylPullback F xi)) p*coherentCoefficient p x)) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with p
      simp only [linearCoherentOutput]
      rw [normalized_coherent_weyl_expectation,linear_outcome_weyl_phase]
      simp only [starRingEnd_apply]
      ring
    _ = _ := by
      rw [coherent_overlap_weyl_integral,← mul_assoc,coherent_gaussian_noise_factor]

/-- Every complex trace-class input satisfies the exact Gaussian Weyl law. -/
theorem coherent_gaussian_weyl (F : OnePhaseMatrix) :
    ActualGaussianWeylLaw (coherentGaussianChannel F) F (coherentGaussianNoise F) := by
  intro T xi
  have he : (boundedPairing (weyl xi)).comp (coherentGaussianChannel F).map =
      Complex.exp ((-oneCovarianceForm (coherentGaussianNoise F) xi/2 : ℝ):ℂ) •
        boundedPairing (weyl (oneWeylPullback F xi)) := by
    apply trace_map_ext_matrix_units
    intro i j
    simp only [ContinuousLinearMap.comp_apply,smul_apply,smul_eq_mul,trace_pairing_rank_one_image]
    exact coherent_gaussian_pairing_rank_one F xi (ket i) (ket j)
  have h := congrArg (fun L : FockTraceClass ℕ →L[ℂ] ℂ => L T) he
  change boundedPairing (weyl xi) ((coherentGaussianChannel F).map T) =
    Complex.exp ((-oneCovarianceForm (coherentGaussianNoise F) xi/2 : ℝ):ℂ) *
      boundedPairing (weyl (oneWeylPullback F xi)) T at h
  simpa only [bounded_pairing_apply,trace_cyclic] using h

/-- All-reference entanglement breaking is derived from the actual output integral. -/
theorem coherent_gaussian_entanglement_breaking (F : OnePhaseMatrix) :
    (coherentGaussianChannel F).IsEntanglementBreaking :=
  coherent_measure_prepare_entanglement_breaking _ _ _

end Inflation.Bosonic

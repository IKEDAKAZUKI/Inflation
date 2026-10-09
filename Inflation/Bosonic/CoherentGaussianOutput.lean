import Inflation.Bosonic.CoherentPointwise
import Inflation.Bosonic.CoherentFourier
import Inflation.Bosonic.GaussianWeylAction

/-! Original physical coherent means and bounded Weyl expectations.
The classical outcome matrix can have either determinant sign or be singular. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open MeasureTheory InnerProductSpace Filter Topology FockTraceClass
open scoped ENNReal ComplexOrder

lemma displacement_commutation_full_phase (a z : ℂ) :
    (displacement a).comp (displacement z) =
      Complex.exp (a*star z-star a*z) • (displacement z).comp (displacement a) := by
  rw [displacement_comp,displacement_comp,add_comm z a,smul_smul]
  congr 1
  simp only [displacementPhase,← Complex.exp_add]
  congr 1
  ring

/-- The prepared state's vacuum covariance and original physical mean. -/
theorem normalized_coherent_weyl_expectation (xi : WeylSpace) (p : ℝ × ℝ) :
    inner ℂ (normalizedCoherent (planeAmplitude p))
      (weyl xi (normalizedCoherent (planeAmplitude p))) =
      Complex.exp ((-‖xi‖^2/4 : ℝ):ℂ) * coherentPhase (weylAmplitude xi) p := by
  have h := congrArg (fun L : FockOperator ℕ => L (ket 0))
    (displacement_commutation_full_phase (weylAmplitude xi) (planeAmplitude p))
  change displacement (weylAmplitude xi) (displacement (planeAmplitude p) (ket 0)) =
    coherentPhase (weylAmplitude xi) p •
      displacement (planeAmplitude p) (displacement (weylAmplitude xi) (ket 0)) at h
  change inner ℂ (displacement (planeAmplitude p) (ket 0))
    (displacement (weylAmplitude xi) (displacement (planeAmplitude p) (ket 0))) = _
  rw [h,inner_smul_right,displacement_inner]
  change coherentPhase (weylAmplitude xi) p * inner ℂ (ket 0) (weyl xi (ket 0)) = _
  rw [weyl_vacuum_expectation,mul_comm]

def linearOutcome (F : OnePhaseMatrix) (p : ℝ × ℝ) : ℝ × ℝ :=
  (F 0 0*p.1+F 0 1*p.2,F 1 0*p.1+F 1 1*p.2)

lemma linear_outcome_continuous (F : OnePhaseMatrix) : Continuous (linearOutcome F) := by
  unfold linearOutcome
  fun_prop

def linearCoherentOutput (F : OnePhaseMatrix) (p : ℝ × ℝ) : FockSpace ℕ :=
  normalizedCoherent (planeAmplitude (linearOutcome F p))

lemma linear_coherent_output_continuous (F : OnePhaseMatrix) : Continuous (linearCoherentOutput F) :=
  normalized_coherent_continuous.comp (plane_amplitude_continuous.comp (linear_outcome_continuous F))

lemma linear_coherent_output_norm (F : OnePhaseMatrix) (p : ℝ × ℝ) :
    ‖linearCoherentOutput F p‖=1 := normalized_coherent_norm _

/-- The outcome change pulls back the original Weyl parameter by F transpose. -/
theorem linear_outcome_weyl_phase (F : OnePhaseMatrix) (xi : WeylSpace) (p : ℝ × ℝ) :
    coherentPhase (weylAmplitude xi) (linearOutcome F p) =
      coherentPhase (weylAmplitude (oneWeylPullback F xi)) p := by
  rw [coherent_phase_quadratures,coherent_phase_quadratures]
  congr 2
  simp [linearOutcome,oneWeylPullback,Fin.sum_univ_two] <;> ring

/-- The original all-vector L2 weak integral is also its coherent-overlap integral. -/
theorem coherent_overlap_weak_integral (m : ℝ × ℝ → ℂ)
    (hm : AEStronglyMeasurable m (volume : Measure (ℝ × ℝ)))
    (K : ℝ) (hK : ∀ p, ‖m p‖ ≤ K) (x y : FockSpace ℕ) :
    (∫ p : ℝ × ℝ, star (coherentCoefficient p x) * (m p*coherentCoefficient p y)) =
      inner ℂ x (coherentWeakIntegral m hm K hK y) := by
  rw [coherent_weak_pairing]
  apply integral_congr_ae
  filter_upwards [coherent_analysis_pointwise x,coherent_analysis_pointwise y] with p hx hy
  rw [hx,hy]

/-- Exact Fourier transform of the original coherent-overlap weight. -/
theorem coherent_overlap_weyl_integral (xi : WeylSpace) (x y : FockSpace ℕ) :
    (∫ p : ℝ × ℝ, star (coherentCoefficient p x) *
      (coherentPhase (weylAmplitude xi) p*coherentCoefficient p y)) =
      Complex.exp ((-‖xi‖^2/4 : ℝ):ℂ) * inner ℂ x (weyl xi y) := by
  rw [coherent_overlap_weak_integral _ (coherent_phase_continuous _).aestronglyMeasurable
    1 (fun p => (coherent_phase_norm _ p).le),coherent_weyl_fourier,
    smul_apply,inner_smul_right]

end Inflation.Bosonic

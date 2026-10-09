import Inflation.Bosonic.SharpMeasurePrepare
import Inflation.Bosonic.PositionWeyl
import Inflation.Bosonic.GaussianPreparedOutcomes

/-! A Gaussian channel whose response has a single measured quadrature.
Its measurement is sharp, with exactly zero added measurement noise. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open MeasureTheory InnerProductSpace Filter Topology FockTraceClass
open scoped ENNReal ComplexOrder

def columnResponse (v : Fin 2 → ℝ) : OnePhaseMatrix := fun i j => if j=0 then v i else 0

def responseScalar (v : Fin 2 → ℝ) (xi : WeylSpace) : ℝ := v 0*xi 0+v 1*xi 1

lemma column_response_pullback (v : Fin 2 → ℝ) (xi : WeylSpace) :
    oneWeylPullback (columnResponse v) xi=positionWeylParameter (responseScalar v xi) := by
  ext i
  fin_cases i <;> simp [columnResponse,oneWeylPullback,positionWeylParameter,responseScalar,Fin.sum_univ_two] <;> ring

def sharpCoherentOutput (v : Fin 2 → ℝ) (q : ℝ) : FockSpace ℕ :=
  linearCoherentOutput (columnResponse v) (q/Real.sqrt 2,0)

lemma sharp_coherent_output_continuous (v : Fin 2 → ℝ) : Continuous (sharpCoherentOutput v) := by
  exact (linear_coherent_output_continuous _).comp (by fun_prop)

lemma sharp_coherent_output_norm (v : Fin 2 → ℝ) (q : ℝ) : ‖sharpCoherentOutput v q‖=1 :=
  linear_coherent_output_norm _ _

lemma sharp_outcome_phase (t q : ℝ) :
    coherentPhase (weylAmplitude (positionWeylParameter t)) (q/Real.sqrt 2,0)=positionPhase t q := by
  rw [coherent_phase_quadratures]
  unfold positionPhase
  have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)).ne'
  have he : Real.sqrt 2*(t*(q/Real.sqrt 2)+0*0)=t*q := by simp only [mul_zero,add_zero]; field_simp
  simp only [positionWeylParameter,WithLp.ofLp_toLp,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_fin_one,he,Complex.ofReal_mul]
  ring_nf

lemma sharp_coherent_output_weyl (v : Fin 2 → ℝ) (q : ℝ) (xi : WeylSpace) :
    boundedPairing (weyl xi) (rankOneOp (sharpCoherentOutput v q) (sharpCoherentOutput v q)) =
      Complex.exp ((-‖xi‖^2/4 : ℝ):ℂ) * positionPhase (responseScalar v xi) q := by
  rw [bounded_pairing_apply,trace_cyclic]
  change fockTrace ((rankOneOp (linearCoherentOutput (columnResponse v) (q/Real.sqrt 2,0))
    (linearCoherentOutput (columnResponse v) (q/Real.sqrt 2,0))).val * weyl xi) = _
  rw [linear_coherent_density_weyl,column_response_pullback,sharp_outcome_phase]

def sharpGaussianCore (v : Fin 2 → ℝ) : FockChannel ℕ ℕ :=
  sharpMeasurePrepare (sharpCoherentOutput v) (sharp_coherent_output_continuous v)
    (sharp_coherent_output_norm v)

lemma sharp_gaussian_dyad_pairing (v : Fin 2 → ℝ) (xi : WeylSpace) (x y : FockSpace ℕ) :
    boundedPairing (weyl xi) ((sharpGaussianCore v).map (rankOneOp x y)) =
      Complex.exp ((-‖xi‖^2/4 : ℝ):ℂ) * inner ℂ y (weyl (oneWeylPullback (columnResponse v) xi) x) := by
  change boundedPairing (weyl xi) (sharpLocalMap _ _ _ (rankOneOp x y)) = _
  rw [sharp_local_dyad,sharpProductIntegral,
    ← (boundedPairing (weyl xi)).integral_comp_comm
      (sharp_product_integrable _ (sharp_coherent_output_continuous v) (sharp_coherent_output_norm v) x y)]
  simp only [map_smul,smul_eq_mul,sharp_coherent_output_weyl]
  calc
    _ = Complex.exp ((-‖xi‖^2/4 : ℝ):ℂ) *
        (∫ q : ℝ, positionPhase (responseScalar v xi) q * inner ℂ (positionAnalysis y q) (positionAnalysis x q)) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with q
      simp only [positionDyadWeight,RCLike.inner_apply,starRingEnd_apply]
      ring
    _ = _ := by rw [position_fourier_pairing,column_response_pullback]

/-- The characteristic law holds for all complex trace-class inputs. -/
theorem sharp_gaussian_core_weyl (v : Fin 2 → ℝ) :
    ActualGaussianWeylLaw (sharpGaussianCore v) (columnResponse v) ((1/2:ℝ) • (1 : OnePhaseMatrix)) := by
  intro T xi
  have he : (boundedPairing (weyl xi)).comp (sharpGaussianCore v).map =
      Complex.exp ((-‖xi‖^2/4 : ℝ):ℂ) • boundedPairing (weyl (oneWeylPullback (columnResponse v) xi)) := by
    apply trace_map_ext_matrix_units
    intro i j
    simp only [ContinuousLinearMap.comp_apply,smul_apply,smul_eq_mul,trace_pairing_rank_one_image]
    exact sharp_gaussian_dyad_pairing v xi (ket i) (ket j)
  have h := congrArg (fun L : FockTraceClass ℕ →L[ℂ] ℂ => L T) he
  change boundedPairing (weyl xi) ((sharpGaussianCore v).map T)=
    Complex.exp ((-‖xi‖^2/4 : ℝ):ℂ)*boundedPairing (weyl (oneWeylPullback (columnResponse v) xi)) T at h
  rw [one_covariance_form_scalar]
  have hn : -((1/2:ℝ)*‖xi‖^2)/2 = -‖xi‖^2/4 := by ring
  rw [hn]
  simpa only [bounded_pairing_apply,trace_cyclic] using h

/-- Sharp measurement plus actual outcome preparation is all-reference EB. -/
theorem sharp_gaussian_core_eb (v : Fin 2 → ℝ) : (sharpGaussianCore v).IsEntanglementBreaking :=
  sharp_measure_prepare_eb _ _ _

end Inflation.Bosonic

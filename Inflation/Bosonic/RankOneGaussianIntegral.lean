import Inflation.Bosonic.RankOnePVM
import Inflation.Bosonic.SharpStateWeightedOutput

/-! The original rank-one Gaussian channel as an actual normalized output
integral with Y_P=Y and a sharp Y_M=0 measurement. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open MeasureTheory InnerProductSpace Filter Topology FockTraceClass
open scoped ENNReal ComplexOrder

def rankOneMeasurementWeight (X : Mat2) (hd : Matrix.det X=0) (hX : X ≠ 0)
    (T : FockTraceClass ℕ) (q : ℝ) : ℂ :=
  positionOutcomeDensity ((rankOneInputChannel X hd hX).map T) q

def rankOnePreparedState (X Y : Mat2) (hd : Matrix.det X=0) (hX : X ≠ 0)
    (hY : Y.PosSemidef) (hy : 1/2 ≤ Real.sqrt (Matrix.det Y)) (q : ℝ) : FockTraceClass ℕ :=
  (sharpGaussianPost Y hY hy).map
    (rankOneOp (sharpCoherentOutput (rankOneCoreVector X Y hd hX) q)
      (sharpCoherentOutput (rankOneCoreVector X Y hd hX) q))

/-- The measurement is positive on every original positive input. -/
theorem rank_one_measurement_weight_positive (X : Mat2) (hd : Matrix.det X=0) (hX : X ≠ 0)
    (T : FockTraceClass ℕ) (hT : 0 ≤ T.val) :
    ∀ᵐ q ∂(volume : Measure ℝ), 0 ≤ rankOneMeasurementWeight X hd hX T q :=
  position_outcome_positive _ ((rankOneInputChannel X hd hX).positive T hT)

/-- The outcome weights are integrable and retain the trace on complex inputs. -/
theorem rank_one_measurement_normalization (X : Mat2) (hd : Matrix.det X=0) (hX : X ≠ 0)
    (T : FockTraceClass ℕ) :
    Integrable (rankOneMeasurementWeight X hd hX T) ∧
      (∫ q : ℝ, rankOneMeasurementWeight X hd hX T q)=trace T := by
  have h := position_outcome_normalization ((rankOneInputChannel X hd hX).map T)
  exact ⟨h.1,h.2.trans ((rankOneInputChannel X hd hX).trace_preserving T)⟩

/-- The same state-weighted measurement has the original trace-norm budget. -/
theorem rank_one_measurement_norm (X : Mat2) (hd : Matrix.det X=0) (hX : X ≠ 0)
    (T : FockTraceClass ℕ) :
    (∫ q : ℝ, ‖rankOneMeasurementWeight X hd hX T q‖) ≤ ‖T‖ := by
  have h := position_outcome_norm ((rankOneInputChannel X hd hX).map T)
  rw [L1.norm_eq_integral_norm] at h
  refine h.trans ?_
  exact isometry_push_norm_le (rankOneMeasurementUnitary X hd hX).toLinearIsometry T

/-- Each outcome uses an actual positive trace-one Gaussian density. -/
theorem rank_one_prepared_state_density (X Y : Mat2) (hd : Matrix.det X=0) (hX : X ≠ 0)
    (hY : Y.PosSemidef) (hy : 1/2 ≤ Real.sqrt (Matrix.det Y)) (q : ℝ) :
    IsDensity (rankOnePreparedState X Y hd hX hY hy q) := by
  apply (sharpGaussianPost Y hY hy).map_density
  exact ⟨rank_one_nonneg _,by simp [rankOneOp_trace,sharp_coherent_output_norm]⟩

/-- The same channel output, with a proved trace-norm-integrable state-weighted integrand. -/
theorem actual_rank_one_state_weighted_integral (C : FockChannel ℕ ℕ) (X Y : Mat2)
    (hC : ActualGaussianWeylLaw C X Y) (hd : Matrix.det X=0) (hX : X ≠ 0)
    (hY : Y.PosSemidef) (hy : 1/2 ≤ Real.sqrt (Matrix.det Y)) (T : FockTraceClass ℕ) :
    Integrable (fun q : ℝ => rankOneMeasurementWeight X hd hX T q • rankOnePreparedState X Y hd hX hY hy q) ∧
      C.map T = ∫ q : ℝ, rankOneMeasurementWeight X hd hX T q • rankOnePreparedState X Y hd hX hY hy q := by
  rw [actual_rank_one_gaussian_eq_measure_prepare C X Y hC hd hX hY hy]
  exact processed_sharp_integral (rankOneInputChannel X hd hX) (sharpGaussianPost Y hY hy)
    (sharpCoherentOutput (rankOneCoreVector X Y hd hX)) (sharp_coherent_output_continuous _)
    (sharp_coherent_output_norm _) T

/-- The same original reference extension also has an integrable actual outcome density. -/
theorem actual_rank_one_reference_integral (C : FockChannel ℕ ℕ) (X Y : Mat2)
    (hC : ActualGaussianWeylLaw C X Y) (hd : Matrix.det X=0) (hX : X ≠ 0)
    (hY : Y.PosSemidef) (hy : 1/2 ≤ Real.sqrt (Matrix.det Y)) (κ : Type)
    (T : FockTraceClass (ℕ × κ)) :
    let out := sharpCoherentOutput (rankOneCoreVector X Y hd hX)
    let J := preparedSpectralIsometry (positionReferenceIsometry (κ:=κ)) out
      (sharp_coherent_output_continuous _) (sharp_coherent_output_norm _)
    let pre := rankOneInputChannel X hd hX
    let post := sharpGaussianPost Y hY hy
    Integrable (fun q : ℝ => post.tensor κ (spectralReduction J (pre.tensor κ T) q)) ∧
      C.tensor κ T = ∫ q : ℝ, post.tensor κ (spectralReduction J (pre.tensor κ T) q) := by
  rw [actual_rank_one_gaussian_eq_measure_prepare C X Y hC hd hX hY hy]
  exact processed_sharp_reference_integral (rankOneInputChannel X hd hX) (sharpGaussianPost Y hY hy)
    (sharpCoherentOutput (rankOneCoreVector X Y hd hX))
    (sharp_coherent_output_continuous (rankOneCoreVector X Y hd hX))
    (sharp_coherent_output_norm (rankOneCoreVector X Y hd hX)) κ T

/-- Characteristic covariance Y and exactly the original mean lambda=v*q. -/
theorem rank_one_prepared_state_weyl (X Y : Mat2) (hd : Matrix.det X=0) (hX : X ≠ 0)
    (hY : Y.PosSemidef) (hy : 1/2 ≤ Real.sqrt (Matrix.det Y)) (q : ℝ) (xi : WeylSpace) :
    fockTrace ((rankOnePreparedState X Y hd hX hY hy q).val * weyl xi) =
      Complex.exp ((-oneCovarianceForm Y xi/2 : ℝ):ℂ) *
        positionPhase (responseScalar (rankOneFactors X hd hX).output xi) q := by
  have h := actual_gaussian_coherent_preparation_weyl (sharpGaussianPost Y hY hy)
    (sharpPreparationResponse Y) (sharpPreparationNoise Y) (columnResponse (rankOneCoreVector X Y hd hX))
    (sharp_gaussian_post_weyl Y hY hy) (q/Real.sqrt 2,0) xi
  rw [sharp_preparation_covariance Y hY hy] at h
  change fockTrace ((rankOnePreparedState X Y hd hX hY hy q).val * weyl xi) = _ at h
  rw [rankOneCoreVector,compensated_sharp_response Y hY hy,column_response_pullback,sharp_outcome_phase] at h
  exact h

/-- The measured quadratures produce no extra Fourier noise. -/
theorem rank_one_measurement_characteristic (C : FockChannel ℕ ℕ) (X Y : Mat2)
    (hC : ActualGaussianWeylLaw C X Y) (hd : Matrix.det X=0) (hX : X ≠ 0)
    (hY : Y.PosSemidef) (hy : 1/2 ≤ Real.sqrt (Matrix.det Y)) (T : FockTraceClass ℕ) (xi : WeylSpace) :
    (∫ q : ℝ, positionPhase (responseScalar (rankOneFactors X hd hX).output xi) q *
      rankOneMeasurementWeight X hd hX T q) = fockTrace (T.val * weyl (oneWeylPullback X xi)) := by
  have hI := actual_rank_one_state_weighted_integral C X Y hC hd hX hY hy T
  have hout : boundedPairing (weyl xi) (C.map T) =
      Complex.exp ((-oneCovarianceForm Y xi/2 : ℝ):ℂ) *
        (∫ q : ℝ, positionPhase (responseScalar (rankOneFactors X hd hX).output xi) q *
          rankOneMeasurementWeight X hd hX T q) := by
    rw [hI.2,← (boundedPairing (weyl xi)).integral_comp_comm hI.1]
    simp only [map_smul,smul_eq_mul]
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with q
    rw [bounded_pairing_apply,trace_cyclic,rank_one_prepared_state_weyl]
    ring
  apply mul_left_cancel₀ (Complex.exp_ne_zero ((-oneCovarianceForm Y xi/2 : ℝ):ℂ))
  rw [← hout]
  simpa only [bounded_pairing_apply,trace_cyclic] using hC T xi

end Inflation.Bosonic

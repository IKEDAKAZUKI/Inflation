import Mukanov.QSI.SlowResponse
import Mukanov.QSI.WassersteinCoupling
import Mukanov.Gaussian.Covariance
import Mukanov.Gaussian.TwoByTwoPSD

namespace Mukanov
open MeasureTheory ProbabilityTheory
open scoped ComplexOrder NNReal

/-- A vector with the genuine Euclidean norm, rather than the sup norm on a
function type. -/
noncomputable def qsiFastVector (mu : ℝ) : EuclideanSpace ℝ Quad :=
  WithLp.toLp 2 (qsiFastRow mu)

lemma qsiFastVector_ne_zero {mu : ℝ} (hmu : 0 < mu) (hl : mu < 3/2) :
    qsiFastVector mu ≠ 0 := by
  intro hz
  have h1 := congrArg (fun x : EuclideanSpace ℝ Quad => x 1) hz
  have hg : qsiGap mu ≠ 0 := (qsiGap_properties hmu hl).1.ne'
  simp [qsiFastVector, qsiFastRow, hg, hmu.ne'] at h1

noncomputable def qsiCoherentVector (mu n : ℝ) : EuclideanSpace ℝ Quad :=
  (Real.sqrt (2*n) / ‖qsiFastVector mu‖) • qsiFastVector mu

@[simp] theorem vacuumCovariance_trace : Matrix.trace vacuumCovariance = (1 : ℝ) := by
  simp [vacuumCovariance, Matrix.trace, Fin.sum_univ_two]

/-- The source vacuum covariance satisfies the uncertainty condition exactly. -/
theorem vacuumCovariance_quantum : IsQuantumCovariance vacuumCovariance := by
  unfold IsQuantumCovariance covarianceUncertaintyMatrix vacuumCovariance
  apply hermitian_fin2_posSemidef_of_trace_det_nonneg
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [complexify2, Mat2.omega, Mat2.ofEntries, Matrix.IsHermitian,
        Matrix.conjTranspose_apply] <;> ring
  · simp [Matrix.trace, complexify2, Mat2.omega, Mat2.ofEntries, Fin.sum_univ_two]
  · simp [Matrix.det_fin_two, complexify2, Mat2.omega, Mat2.ofEntries]
    ring_nf
    norm_num [Complex.I_sq]

/-- The manuscript's Gaussian energy set, in Hamiltonian coordinates. -/
def QSIInputAdmissible (n : ℝ) (d : EuclideanSpace ℝ Quad) (C : Mat2) : Prop :=
  IsQuantumCovariance C ∧ ‖d‖^2 + Matrix.trace C ≤ 2*n+1

theorem qsiCoherentVector_norm {mu n : ℝ} (hmu : 0 < mu) (hl : mu < 3/2) :
    ‖qsiCoherentVector mu n‖ = Real.sqrt (2*n) := by
  have hq : 0 < ‖qsiFastVector mu‖ := norm_pos_iff.mpr (qsiFastVector_ne_zero hmu hl)
  simp only [qsiCoherentVector, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hq.le)]
  exact div_mul_cancel₀ _ hq.ne'

theorem qsiCoherentVector_energy {mu n : ℝ}
    (hmu : 0 < mu) (hl : mu < 3/2) (hn : 0 ≤ n) :
    ‖qsiCoherentVector mu n‖^2 + Matrix.trace vacuumCovariance = 2*n+1 := by
  rw [qsiCoherentVector_norm hmu hl, Real.sq_sqrt (by positivity), vacuumCovariance_trace]

theorem qsiCoherentVector_admissible {mu n : ℝ}
    (hmu : 0 < mu) (hl : mu < 3/2) (hn : 0 ≤ n) :
    QSIInputAdmissible n (qsiCoherentVector mu n) vacuumCovariance :=
  ⟨vacuumCovariance_quantum, (qsiCoherentVector_energy hmu hl hn).le⟩

/-- Exact and reduced one-time means use the actual response rows. -/
noncomputable def qsiExactFieldMean (mu t : ℝ) (d : EuclideanSpace ℝ Quad) : ℝ :=
  ∑ i, qsiExactResponseRow mu t i * d i
noncomputable def qsiSlowFieldMean (mu t : ℝ) (d : EuclideanSpace ℝ Quad) : ℝ :=
  ∑ i, qsiSlowResponseRow mu t i * d i

theorem qsi_field_mean_difference {mu : ℝ} (hmu : 0 < mu) (hl : mu < 3/2)
    (t : ℝ) (d : EuclideanSpace ℝ Quad) :
    qsiExactFieldMean mu t d - qsiSlowFieldMean mu t d =
      Real.exp (t*qsiLambdaFast mu) * inner ℝ (qsiFastVector mu) d := by
  have he := qsi_slow_response_error_exact hmu hl t
  have h0 := congrFun he 0
  have h1 := congrFun he 1
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h0 h1
  simp [qsiExactFieldMean, qsiSlowFieldMean, PiLp.inner_apply,
    qsiFastVector, Fin.sum_univ_two, RCLike.inner_apply]
  nlinarith [congrArg (fun z : ℝ => z*d 0) h0, congrArg (fun z : ℝ => z*d 1) h1]

/-- The exact coherent mean separation has the lower-witness value without
choosing a numerical singular vector. -/
theorem qsi_coherent_mean_difference_sq {mu n : ℝ}
    (hmu : 0 < mu) (hl : mu < 3/2) (hn : 0 ≤ n) (t : ℝ) :
    (qsiExactFieldMean mu t (qsiCoherentVector mu n) -
      qsiSlowFieldMean mu t (qsiCoherentVector mu n))^2 =
      2*n*‖qsiFastVector mu‖^2 * Real.exp (2*qsiLambdaFast mu*t) := by
  rw [qsi_field_mean_difference hmu hl]
  have hq : ‖qsiFastVector mu‖ ≠ 0 := norm_ne_zero_iff.mpr (qsiFastVector_ne_zero hmu hl)
  rw [qsiCoherentVector, inner_smul_right, real_inner_self_eq_norm_sq]
  have he : Real.exp (2*qsiLambdaFast mu*t) = Real.exp (t*qsiLambdaFast mu)^2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [he]
  have hr : Real.sqrt (2*n)^2 = 2*n := Real.sq_sqrt (by positivity)
  field_simp [hq]
  nlinarith [congrArg (fun z : ℝ => z * ‖qsiFastVector mu‖^4 * Real.exp (t*qsiLambdaFast mu)^2) hr]

/-- A genuine Gaussian-law W2 lower bound with actual QSI coherent means,
valid for all nonnegative exact/reduced variances, including zero variance. -/
theorem qsi_coherent_gaussian_mean_lower {mu n : ℝ}
    (hmu : 0 < mu) (hl : mu < 3/2) (hn : 0 ≤ n) (t : ℝ) (vex vred : ℝ≥0) :
    2*n*‖qsiFastVector mu‖^2 * Real.exp (2*qsiLambdaFast mu*t) ≤
      (wasserstein2Sq
        (gaussianReal (qsiExactFieldMean mu t (qsiCoherentVector mu n)) vex)
        (gaussianReal (qsiSlowFieldMean mu t (qsiCoherentVector mu n)) vred)).toReal := by
  have h := wasserstein2Sq_toReal_mean_lower
    (IsGaussian.memLp_two_id (μ := gaussianReal (qsiExactFieldMean mu t (qsiCoherentVector mu n)) vex))
    (IsGaussian.memLp_two_id (μ := gaussianReal (qsiSlowFieldMean mu t (qsiCoherentVector mu n)) vred))
  simpa only [integral_id_gaussianReal, Real.norm_eq_abs, sq_abs,
    qsi_coherent_mean_difference_sq hmu hl hn t] using h

end Mukanov


namespace Mukanov

/-- The stacked actual response errors form a literal outer product at any
finite collection of observation times, including repeated times. -/
noncomputable def qsiSlowErrorStack {J : Type*} (mu : ℝ) (times : J → ℝ) : Matrix J Quad ℝ :=
  fun j i => qsiExactResponseRow mu (times j) i - qsiSlowResponseRow mu (times j) i

theorem qsiSlowErrorStack_rank_one {J : Type*} {mu : ℝ}
    (hmu : 0 < mu) (hl : mu < 3/2) (times : J → ℝ) :
    qsiSlowErrorStack mu times =
      fun j i => Real.exp (times j * qsiLambdaFast mu) * qsiFastRow mu i := by
  funext j i
  exact congrFun (qsi_slow_response_error_exact hmu hl (times j)) i

/-- Common probe direction maximizes every finite stacked response norm. This
is a Cauchy--Schwarz proof; no numerical singular vectors are used. -/
theorem qsiCoherent_common_maximizer {J : Type*} [Fintype J] {mu : ℝ}
    (hmu : 0 < mu) (hl : mu < 3/2) (times : J → ℝ)
    (d : EuclideanSpace ℝ Quad) (hd : ‖d‖ = 1) :
    (∑ j, (qsiExactFieldMean mu (times j) d - qsiSlowFieldMean mu (times j) d)^2) ≤
      ∑ j, (qsiExactFieldMean mu (times j) (qsiCoherentVector mu (1/2)) -
        qsiSlowFieldMean mu (times j) (qsiCoherentVector mu (1/2)))^2 := by
  apply Finset.sum_le_sum
  intro j _
  rw [qsi_coherent_mean_difference_sq hmu hl (by norm_num)]
  rw [qsi_field_mean_difference hmu hl]
  have hcs := abs_real_inner_le_norm (qsiFastVector mu) d
  rw [hd, mul_one] at hcs
  have hsq : (inner ℝ (qsiFastVector mu) d)^2 ≤ ‖qsiFastVector mu‖^2 := by
    nlinarith [sq_abs (inner ℝ (qsiFastVector mu) d), abs_nonneg (inner ℝ (qsiFastVector mu) d), norm_nonneg (qsiFastVector mu)]
  have he : Real.exp (times j*qsiLambdaFast mu)^2 = Real.exp (2*qsiLambdaFast mu*times j) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [mul_pow, he]
  have h := mul_le_mul_of_nonneg_left hsq (Real.exp_pos (2*qsiLambdaFast mu*times j)).le
  convert h using 1 <;> ring

end Mukanov

import Mukanov.QSI.NoiseDeterminant
import Mukanov.QSI.CoherentProbe
import Mukanov.QSI.SlowBound

namespace Mukanov
open MeasureTheory
open scoped Matrix.Norms.L2Operator

/-- Difference of the exact and slow noise response to the *same* driving
increment. The slow projection is the first row of the exact eigenbasis inverse. -/
noncomputable def qsiNoiseDifferenceRow (mu u : ℝ) : Quad → ℝ :=
  fun j => Real.sqrt mu * ((qsiXMatrix mu u) 0 j -
    Real.exp (u*qsiLambdaSlow mu) * qsiEigenPInv mu 0 j)

/-- The source synchronous noise difference has only the fast mode. -/
theorem qsiNoiseDifferenceRow_exact {mu : ℝ} (hmu : 0 < mu) (hl : mu < 3/2)
    (u : ℝ) (j : Quad) :
    qsiNoiseDifferenceRow mu u j =
      Real.sqrt mu * Real.exp (u*qsiLambdaFast mu) * qsiEigenPInv mu 1 j := by
  unfold qsiNoiseDifferenceRow
  rw [qsiXMatrix_diagonalization hmu hl, qsiDiagonal_exp, qsiEigenPInv_eq hmu hl]
  fin_cases j <;>
    simp [qsiEigenbasis, qsiEigenPInv, Mat2.ofEntries, Matrix.mul_apply,
      Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> ring

/-- The actual scalar quadratic covariance of the shared-noise difference. -/
noncomputable def qsiSynchronousNoiseError (mu a b c t : ℝ) : ℝ :=
  ∫ u in (0:ℝ)..t, ∑ i, ∑ j,
    qsiNoiseDifferenceRow mu u i * qsiDiffusionMatrix a b c i j *
      qsiNoiseDifferenceRow mu u j

theorem qsiSynchronousNoiseError_kernel {mu : ℝ} (hmu : 0 < mu) (hl : mu < 3/2)
    (a b c u : ℝ) :
    (∑ i, ∑ j, qsiNoiseDifferenceRow mu u i * qsiDiffusionMatrix a b c i j *
      qsiNoiseDifferenceRow mu u j) =
      (mu*qsiEigenDiffusion mu a b c 1 1) * Real.exp ((2*qsiLambdaFast mu)*u) := by
  simp only [qsiNoiseDifferenceRow_exact hmu hl]
  have hr := Real.sq_sqrt hmu.le
  calc
    _ = Real.sqrt mu ^ 2 * Real.exp (u*qsiLambdaFast mu)^2 *
        qsiEigenDiffusion mu a b c 1 1 := by
      simp [qsiEigenDiffusion, Matrix.mul_apply, Mat2.transpose,
        Matrix.transpose_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
      ring
    _ = _ := by
      have he : Real.exp (u*qsiLambdaFast mu)^2 = Real.exp ((2*qsiLambdaFast mu)*u) := by
        rw [pow_two, ← Real.exp_add]
        congr 1
        ring
      rw [hr, he]
      ring

/-- Integration proves the noise part of manuscript eq:qsi_fast_error from
the actual exact/reduced kernels, not from a declared variance formula. -/
theorem qsiSynchronousNoiseError_exact {mu : ℝ} (hmu : 0 < mu) (hl : mu < 3/2)
    (a b c t : ℝ) :
    qsiSynchronousNoiseError mu a b c t =
      mu*qsiEigenDiffusion mu a b c 1 1 * qsiH (2*qsiLambdaFast mu) t := by
  unfold qsiSynchronousNoiseError
  simp only [qsiSynchronousNoiseError_kernel hmu hl]
  rw [intervalIntegral.integral_const_mul]
  rw [← qsiH_eq_integral (mul_ne_zero (by norm_num) (qsi_lambdaFast_neg hmu hl).ne)]

/-- Euclidean square of the response error in the physical bound. -/
theorem qsiSlowResponse_norm_sq {mu : ℝ} (hmu : 0 < mu) (hl : mu < 3/2) (t : ℝ) :
    ‖(WithLp.toLp 2 (qsiExactResponseRow mu t - qsiSlowResponseRow mu t) :
      EuclideanSpace ℝ Quad)‖^2 =
      ‖qsiFastVector mu‖^2 * Real.exp (2*qsiLambdaFast mu*t) := by
  rw [qsi_slow_response_error_exact hmu hl]
  change ‖Real.exp (t*qsiLambdaFast mu) • qsiFastVector mu‖^2 = _
  have he : Real.exp (t*qsiLambdaFast mu)^2 = Real.exp (2*qsiLambdaFast mu*t) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_pow, he]
  ring

/-- The deterministic upper-certificate numerator uses the actual response
error and the actual shared-noise integral. Its transport interpretation is
provided separately by a probability coupling. -/
noncomputable def qsiActualSlowUpperSq (mu n a b c V t : ℝ) : ℝ :=
  ((2*n+1) * ‖(WithLp.toLp 2 (qsiExactResponseRow mu t - qsiSlowResponseRow mu t) :
    EuclideanSpace ℝ Quad)‖^2 + qsiSynchronousNoiseError mu a b c t) / V

/-- Actual dynamics give the precise coefficients in the already proved slow
endpoint theorem. V is kept explicit; the manuscript uses mu*Sigma_infty[0,0]. -/
theorem qsiActualSlowUpperSq_eq {mu V : ℝ} (hmu : 0 < mu) (hl : mu < 3/2)
    (hV : V ≠ 0) (n a b c t : ℝ) :
    qsiActualSlowUpperSq mu n a b c V t =
      slowUpperSq (qsiLambdaFast mu) ((2*n+1)*‖qsiFastVector mu‖^2/V)
        (mu*qsiEigenDiffusion mu a b c 1 1/(-2*qsiLambdaFast mu*V)) t := by
  unfold qsiActualSlowUpperSq
  rw [qsiSlowResponse_norm_sq hmu hl, qsiSynchronousNoiseError_exact hmu hl]
  unfold slowUpperSq qsiH
  have hf : qsiLambdaFast mu ≠ 0 := (qsi_lambdaFast_neg hmu hl).ne
  field_simp [hV,hf]
  ring

end Mukanov


namespace Mukanov
open Filter Topology
open scoped Matrix.Norms.L2Operator

/-- The source stationary field normalization, with its indispensable mu factor. -/
noncomputable def qsiStationaryFieldVariance (mu a b c : ℝ) : ℝ :=
  mu * qsiStationaryCovariance mu a b c 0 0

/-- This expression really is the limit of mu*Y_QQ for the actual noise. -/
theorem qsiStationaryFieldVariance_limit {mu : ℝ}
    (hmu : 0 < mu) (hl : mu < 3/2) (a b c : ℝ) :
    Tendsto (fun t => mu * qsiNoise mu t (qsiDiffusionMatrix a b c) 0 0) atTop
      (𝓝 (qsiStationaryFieldVariance mu a b c)) := by
  have h := ((matrix2EntryCLM 0 0).continuous.tendsto
    (qsiStationaryCovariance mu a b c)).comp (qsiNoise_tendsto_stationary hmu hl a b c)
  exact h.const_mul mu

end Mukanov

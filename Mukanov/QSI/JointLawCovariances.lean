import Mukanov.QSI.TwoTimeGaussian

namespace Mukanov
open MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

noncomputable def qsiTwoTimeNoiseCovariance (mu u h : ℝ) (D : Mat2) :
    Matrix QSIJointIndex QSIJointIndex ℝ :=
  finiteNoiseGram D (qsiTwoTimeEarlyKernel mu h) u +
    finiteNoiseGram D (qsiTwoTimeLateKernel mu) h

/-- Initial correlations and independent noise increments give the full
source covariance decomposition. -/
theorem qsiTwoTimeCovariance_decomposition (mu u h : ℝ) (C D : Mat2) :
    qsiTwoTimeCovariance mu u h C D =
      qsiTwoTimeResponse mu u h * C * Matrix.transpose (qsiTwoTimeResponse mu u h) +
      qsiTwoTimeNoiseCovariance mu u h D := by
  simp [qsiTwoTimeCovariance, finiteJointCovariance, qsiTwoTimeNoiseCovariance, add_assoc]

theorem qsiTwoTimeNoiseCovariance_posSemidef (mu : ℝ) {u h : ℝ}
    (hu : 0 ≤ u) (hh : 0 ≤ h) {D : Mat2} (hD : D.PosSemidef) :
    (qsiTwoTimeNoiseCovariance mu u h D).PosSemidef :=
  (finiteNoiseGram_posSemidef hD _ hu).add (finiteNoiseGram_posSemidef hD _ hh)

lemma qsiTwoTimeNoise_same_time (mu u h : ℝ) (D : Mat2) (q i j : Quad) :
    qsiTwoTimeNoiseCovariance mu u h D (q,i) (q,j) =
      finiteNoiseGram D (qsiOneTimeKernel mu) (qsiObservationTime u h q) i j := by
  have he := qsiTwoTimeCovariance_same_time mu u h 0 D q i j
  simpa only [qsiTwoTimeCovariance, qsiOneTimeCovariance, finiteJointCovariance,
    Matrix.mul_zero, Matrix.zero_mul, zero_add, qsiTwoTimeNoiseCovariance] using he

/-- The cross-time block contains the common past noise. The new independent
increment has zero first-observation row, rather than being discarded. -/
theorem qsiTwoTimeNoise_cross_integral (mu u h : ℝ) (D : Mat2) (p q : Quad) :
    qsiTwoTimeNoiseCovariance mu u h D (0,p) (1,q) =
      ∫ s in (0:ℝ)..u,
        (qsiOneTimeKernel mu s * D * Matrix.transpose (qsiOneTimeKernel mu (s+h))) p q := by
  have he := finiteMatrix_integral_entry _
    (finiteNoiseGram_kernel_continuous D (qsiTwoTimeEarlyKernel_continuous mu h)) 0 u (0,p) (1,q)
  have hl := finiteMatrix_integral_entry _
    (finiteNoiseGram_kernel_continuous D (qsiTwoTimeLateKernel_continuous mu)) 0 h (0,p) (1,q)
  change (∫ s in (0:ℝ)..u, qsiTwoTimeEarlyKernel mu h s * D *
    Matrix.transpose (qsiTwoTimeEarlyKernel mu h s)) (0,p) (1,q) +
    (∫ s in (0:ℝ)..h, qsiTwoTimeLateKernel mu s * D *
    Matrix.transpose (qsiTwoTimeLateKernel mu s)) (0,p) (1,q) = _
  rw [he, hl]
  have hz : (∫ s in (0:ℝ)..h, (qsiTwoTimeLateKernel mu s * D *
      Matrix.transpose (qsiTwoTimeLateKernel mu s)) (0,p) (1,q)) = 0 := by
    simp [qsiTwoTimeLateKernel, Matrix.mul_apply, Matrix.transpose_apply]
  rw [hz, add_zero]
  apply intervalIntegral.integral_congr
  intro s _
  simp [qsiTwoTimeEarlyKernel, Matrix.mul_apply, Matrix.transpose_apply]

/-- Multiplication by a fixed right factor and coordinate evaluation commute
with the actual Bochner integral. -/
def matrix2RightEntryCLM (B : Mat2) (i j : Quad) : Mat2 →L[ℝ] ℝ where
  toFun A := (A*B) i j
  map_add' A C := by simp [Matrix.add_mul]
  map_smul' r A := by simp [Matrix.smul_mul]
  cont := by fun_prop

@[simp] theorem matrix2RightEntryCLM_apply (B A : Mat2) (i j : Quad) :
    matrix2RightEntryCLM B i j A = (A*B) i j := rfl

lemma qsiOneTimeKernel_exact_cross (mu s h : ℝ) (D : Mat2) (hmu : 0 ≤ mu) :
    (qsiOneTimeKernel mu s * D * Matrix.transpose (qsiOneTimeKernel mu (s+h))) 0 0 =
      mu * ((qsiXMatrix mu s * D * Matrix.transpose (qsiXMatrix mu s)) *
        Matrix.transpose (qsiXMatrix mu h)) 0 0 := by
  calc
    _ = Real.sqrt mu ^ 2 *
        (qsiXMatrix mu s * D * Matrix.transpose (qsiXMatrix mu (s+h))) 0 0 := by
      simp [qsiOneTimeKernel, Mat2.ofEntries, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.vecMul, dotProduct, Fin.sum_univ_two]
      ring
    _ = _ := by
      rw [Real.sq_sqrt hmu, qsiXMatrix_semigroup]
      simp only [Mat2.transpose, Matrix.transpose_mul, mul_assoc]

/-- Exact source cross covariance mu e_q^T Y(u) X(h)^T e_q. This identifies
the full two-time Gaussian law with the manuscript's OU field law. -/
theorem qsiTwoTimeNoise_exact_cross (mu u h : ℝ) (D : Mat2) (hmu : 0 ≤ mu) :
    qsiTwoTimeNoiseCovariance mu u h D (0,0) (1,0) =
      mu * (qsiNoise mu u D * Matrix.transpose (qsiXMatrix mu h)) 0 0 := by
  rw [qsiTwoTimeNoise_cross_integral]
  simp only [qsiOneTimeKernel_exact_cross mu _ h D hmu]
  rw [intervalIntegral.integral_const_mul]
  congr 1
  have he := (matrix2RightEntryCLM (Matrix.transpose (qsiXMatrix mu h)) 0 0).intervalIntegral_comp_comm (μ := volume) ((qsiNoiseKernel_continuous mu D).intervalIntegrable 0 u)
  simpa only [matrix2RightEntryCLM_apply, qsiNoise_eq_integral, Mat2.transpose] using he

lemma qsiOneTimeKernel_slow_cross (mu s h : ℝ) (D : Mat2) :
    (qsiOneTimeKernel mu s * D * Matrix.transpose (qsiOneTimeKernel mu (s+h))) 1 1 =
      Real.exp (h*qsiLambdaSlow mu) *
        (qsiOneTimeKernel mu s * D * Matrix.transpose (qsiOneTimeKernel mu s)) 1 1 := by
  simp [qsiOneTimeKernel, Mat2.ofEntries, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.vecMul, dotProduct, Fin.sum_univ_two, add_mul, Real.exp_add]
  ring

/-- Source reduced cross covariance Y_s(u) exp(lambda_s h). -/
theorem qsiTwoTimeNoise_slow_cross (mu u h : ℝ) (D : Mat2) :
    qsiTwoTimeNoiseCovariance mu u h D (0,1) (1,1) =
      finiteNoiseGram D (qsiOneTimeKernel mu) u 1 1 * Real.exp (h*qsiLambdaSlow mu) := by
  rw [qsiTwoTimeNoise_cross_integral]
  simp only [qsiOneTimeKernel_slow_cross]
  rw [intervalIntegral.integral_const_mul]
  have he := matrix2_integral_entry _ (qsiOneTimeNoiseKernel_continuous mu D) 0 u 1 1
  have he2 : finiteNoiseGram D (qsiOneTimeKernel mu) u 1 1 =
      ∫ s in (0:ℝ)..u, (qsiOneTimeKernel mu s * D * Matrix.transpose (qsiOneTimeKernel mu s)) 1 1 := by
    simpa only [finiteNoiseGram, Mat2.transpose] using he
  rw [he2, mul_comm]

end Mukanov

namespace Mukanov
open MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

/-- The slow projected diffusion and its integrated field variance. -/
noncomputable def qsiSlowDiffusion (mu a b c : ℝ) : ℝ := mu*qsiEigenDiffusion mu a b c 0 0
noncomputable def qsiSlowFieldNoise (mu a b c t : ℝ) : ℝ :=
  qsiSlowDiffusion mu a b c * qsiH (2*qsiLambdaSlow mu) t

lemma qsiOneTimeKernel_slow_variance (mu s a b c : ℝ) (hmu : 0 ≤ mu) :
    (qsiOneTimeKernel mu s * qsiDiffusionMatrix a b c *
      Matrix.transpose (qsiOneTimeKernel mu s)) 1 1 =
      qsiSlowDiffusion mu a b c * Real.exp ((2*qsiLambdaSlow mu)*s) := by
  calc
    _ = Real.sqrt mu ^ 2 * Real.exp (s*qsiLambdaSlow mu)^2 *
        qsiEigenDiffusion mu a b c 0 0 := by
      simp [qsiOneTimeKernel, qsiEigenDiffusion, Mat2.ofEntries, Matrix.mul_apply,
        Matrix.transpose_apply, Mat2.transpose, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
      ring
    _ = _ := by
      rw [Real.sq_sqrt hmu, pow_two, ← Real.exp_add]
      have he : s*qsiLambdaSlow mu+s*qsiLambdaSlow mu = (2*qsiLambdaSlow mu)*s := by ring
      rw [he]
      unfold qsiSlowDiffusion
      ring

/-- The source reduced OU variance is derived from the actual projected
shared-noise Gram integral. -/
theorem qsiOneTimeNoise_slow_variance {mu : ℝ} (hmu : 0 < mu) (hl : mu < 3/2)
    (a b c t : ℝ) :
    finiteNoiseGram (qsiDiffusionMatrix a b c) (qsiOneTimeKernel mu) t 1 1 =
      qsiSlowFieldNoise mu a b c t := by
  have he := matrix2_integral_entry _
    (qsiOneTimeNoiseKernel_continuous mu (qsiDiffusionMatrix a b c)) 0 t 1 1
  have he2 : finiteNoiseGram (qsiDiffusionMatrix a b c) (qsiOneTimeKernel mu) t 1 1 =
      ∫ s in (0:ℝ)..t, (qsiOneTimeKernel mu s * qsiDiffusionMatrix a b c *
        Matrix.transpose (qsiOneTimeKernel mu s)) 1 1 := by
    simpa only [finiteNoiseGram, Mat2.transpose] using he
  rw [he2]
  simp only [qsiOneTimeKernel_slow_variance mu _ a b c hmu.le]
  rw [intervalIntegral.integral_const_mul]
  have hs : qsiLambdaSlow mu < 0 := by simpa using qsiEigenvalue_neg hmu hl 0
  exact congrArg (fun z => qsiSlowDiffusion mu a b c*z)
    (qsiH_eq_integral (mul_ne_zero (by norm_num) hs.ne) t).symm

/-- Written exactly in the exponential convention of the source scalar law. -/
theorem qsiSlowFieldNoise_source_formula (mu a b c t : ℝ) :
    qsiSlowFieldNoise mu a b c t =
      qsiSlowDiffusion mu a b c * (1-Real.exp (2*qsiLambdaSlow mu*t))/(-2*qsiLambdaSlow mu) := by
  unfold qsiSlowFieldNoise qsiH
  ring

noncomputable def qsiSourceExactNoise (mu u h : ℝ) (D : Mat2) : Mat2 :=
  Mat2.ofEntries (mu*qsiNoise mu u D 0 0)
    (mu*(qsiNoise mu u D * Matrix.transpose (qsiXMatrix mu h)) 0 0)
    (mu*(qsiNoise mu u D * Matrix.transpose (qsiXMatrix mu h)) 0 0)
    (mu*qsiNoise mu (u+h) D 0 0)

noncomputable def qsiSourceSlowNoise (mu a b c u h : ℝ) : Mat2 :=
  Mat2.ofEntries (qsiSlowFieldNoise mu a b c u)
    (qsiSlowFieldNoise mu a b c u * Real.exp (h*qsiLambdaSlow mu))
    (qsiSlowFieldNoise mu a b c u * Real.exp (h*qsiLambdaSlow mu))
    (qsiSlowFieldNoise mu a b c (u+h))

/-- Every entry of the exact source bivariate noise matrix, including its
cross covariance, is a marginal of the shared Gaussian construction. -/
theorem qsiTwoTimeNoise_source_exact (mu : ℝ) {u h : ℝ} (hu : 0 ≤ u) (hh : 0 ≤ h)
    {D : Mat2} (hD : D.PosSemidef) (hmu : 0 ≤ mu) :
    (qsiTwoTimeNoiseCovariance mu u h D).submatrix (qsiProtocolSelect 0) (qsiProtocolSelect 0) =
      qsiSourceExactNoise mu u h D := by
  have hs := (Matrix.isHermitian_iff_isSymm.mp
    (qsiTwoTimeNoiseCovariance_posSemidef mu hu hh hD).isHermitian).apply (0,0) (1,0)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.submatrix_apply, qsiProtocolSelect, qsiSourceExactNoise,
      Mat2.ofEntries, qsiTwoTimeNoise_same_time, qsiObservationTime,
      qsiOneTimeNoise_exact_variance mu _ D hmu, qsiTwoTimeNoise_exact_cross mu u h D hmu, hs]

/-- Every entry of the source reduced bivariate noise matrix is retained. -/
theorem qsiTwoTimeNoise_source_slow {mu u h a b c : ℝ}
    (hmu : 0 < mu) (hl : mu < 3/2) (hu : 0 ≤ u) (hh : 0 ≤ h)
    (hD : (qsiDiffusionMatrix a b c).PosSemidef) :
    (qsiTwoTimeNoiseCovariance mu u h (qsiDiffusionMatrix a b c)).submatrix
      (qsiProtocolSelect 1) (qsiProtocolSelect 1) = qsiSourceSlowNoise mu a b c u h := by
  have hs := (Matrix.isHermitian_iff_isSymm.mp
    (qsiTwoTimeNoiseCovariance_posSemidef mu hu hh hD).isHermitian).apply (0,1) (1,1)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.submatrix_apply, qsiProtocolSelect, qsiSourceSlowNoise,
      Mat2.ofEntries, qsiTwoTimeNoise_same_time, qsiObservationTime,
      qsiTwoTimeNoise_slow_cross, qsiOneTimeNoise_slow_variance hmu hl, hs]

/-- The full exact law has precisely M_ex C M_ex^T + K_ex, not a formal
covariance proxy or an independent-observation replacement. -/
theorem qsiTwoTimeFieldLaw_source_exact (mu : ℝ) {u h : ℝ} (hu : 0 ≤ u) (hh : 0 ≤ h)
    (d : EuclideanSpace ℝ Quad) (C : Mat2) {D : Mat2} (hD : D.PosSemidef) (hmu : 0 ≤ mu) :
    qsiTwoTimeFieldLaw mu u h d C D 0 =
      multivariateGaussian (gaussianSelectCLM (qsiProtocolSelect 0) (qsiTwoTimeMean mu u h d))
        ((qsiTwoTimeResponse mu u h).submatrix (qsiProtocolSelect 0) id * C *
          Matrix.transpose ((qsiTwoTimeResponse mu u h).submatrix (qsiProtocolSelect 0) id) +
          qsiSourceExactNoise mu u h D) := by
  unfold qsiTwoTimeFieldLaw
  rw [qsiTwoTimeCovariance_decomposition]
  simp only [Matrix.submatrix_add, Pi.add_apply, covariance_congruence_submatrix]
  rw [qsiTwoTimeNoise_source_exact mu hu hh hD hmu]

theorem qsiTwoTimeFieldLaw_source_slow {mu u h a b c : ℝ}
    (hmu : 0 < mu) (hl : mu < 3/2) (hu : 0 ≤ u) (hh : 0 ≤ h)
    (d : EuclideanSpace ℝ Quad) (C : Mat2)
    (hD : (qsiDiffusionMatrix a b c).PosSemidef) :
    qsiTwoTimeFieldLaw mu u h d C (qsiDiffusionMatrix a b c) 1 =
      multivariateGaussian (gaussianSelectCLM (qsiProtocolSelect 1) (qsiTwoTimeMean mu u h d))
        ((qsiTwoTimeResponse mu u h).submatrix (qsiProtocolSelect 1) id * C *
          Matrix.transpose ((qsiTwoTimeResponse mu u h).submatrix (qsiProtocolSelect 1) id) +
          qsiSourceSlowNoise mu a b c u h) := by
  unfold qsiTwoTimeFieldLaw
  rw [qsiTwoTimeCovariance_decomposition]
  simp only [Matrix.submatrix_add, Pi.add_apply, covariance_congruence_submatrix]
  rw [qsiTwoTimeNoise_source_slow hmu hl hu hh hD]

end Mukanov

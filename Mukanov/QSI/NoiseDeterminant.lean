import Mukanov.QSI.SlowResponse

namespace Mukanov
open MeasureTheory Set
open scoped Matrix.Norms.L2Operator

/-- Exponential integral at a nonzero real rate. -/
noncomputable def qsiH (alpha t : ℝ) : ℝ :=
  (Real.exp (alpha * t) - 1) / alpha

theorem qsiH_eq_integral {alpha : ℝ} (ha : alpha ≠ 0) (t : ℝ) :
    qsiH alpha t = ∫ u in (0:ℝ)..t, Real.exp (alpha * u) := by
  have hd (u : ℝ) : HasDerivAt (fun x => Real.exp (alpha*x)/alpha)
      (Real.exp (alpha*u)) u := by
    simpa [ha] using (((hasDerivAt_id u).const_mul alpha).exp).div_const alpha
  have hc : Continuous (fun u : ℝ => Real.exp (alpha*u)) := by fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => hd u) (hc.intervalIntegrable 0 t)
  simpa [qsiH, sub_div] using h.symm

/-- Actual diffusion after the proved drift-eigenbasis change. -/
noncomputable def qsiEigenDiffusion (mu a b c : ℝ) : Mat2 :=
  qsiEigenPInv mu * qsiDiffusionMatrix a b c * (qsiEigenPInv mu).transpose

noncomputable def qsiSpectralNoise (mu a b c t : ℝ) : Mat2 :=
  fun i j => qsiEigenDiffusion mu a b c i j *
    qsiH (qsiEigenvalue mu i + qsiEigenvalue mu j) t

lemma qsiPInv_mul_P {mu : ℝ} (hmu : 0 < mu) (hl : mu < 3/2) :
    qsiEigenPInv mu * qsiEigenbasis mu = 1 := by
  rw [← qsiEigenPInv_eq hmu hl]
  exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (qsiEigenbasis_unit hmu hl))

lemma qsiP_mul_PInv {mu : ℝ} (hmu : 0 < mu) (hl : mu < 3/2) :
    qsiEigenbasis mu * qsiEigenPInv mu = 1 := by
  rw [← qsiEigenPInv_eq hmu hl]
  exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (qsiEigenbasis_unit hmu hl))

lemma qsiEigen_noise_kernel {mu : ℝ} (hmu : 0 < mu) (hl : mu < 3/2)
    (a b c u : ℝ) :
    qsiEigenPInv mu * (qsiXMatrix mu u * qsiDiffusionMatrix a b c *
      (qsiXMatrix mu u).transpose) * (qsiEigenPInv mu).transpose =
      fun i j => qsiEigenDiffusion mu a b c i j *
        Real.exp ((qsiEigenvalue mu i + qsiEigenvalue mu j) * u) := by
  rw [qsiXMatrix_diagonalization hmu hl, qsiDiagonal_exp, qsiEigenPInv_eq hmu hl]
  have hp := qsiPInv_mul_P hmu hl
  have he : qsiEigenPInv mu *
      (qsiEigenbasis mu * Matrix.diagonal (fun i => Real.exp (u * qsiEigenvalue mu i)) *
        qsiEigenPInv mu) =
      Matrix.diagonal (fun i => Real.exp (u * qsiEigenvalue mu i)) * qsiEigenPInv mu := by
    rw [← mul_assoc, ← mul_assoc, hp, one_mul]
  have ht := congrArg Matrix.transpose he
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose] at ht
  simp only [Mat2.transpose, Matrix.transpose_mul, mul_assoc]
  rw [← mul_assoc, ← mul_assoc, hp, one_mul]
  simp only [mul_assoc] at ht
  rw [ht]
  ext i j
  rw [add_mul, Real.exp_add]
  fin_cases i <;> fin_cases j <;>
    simp [Mat2.transpose, Matrix.transpose_apply, Matrix.mul_apply, Fin.sum_univ_two, qsiEigenDiffusion,
      Real.exp_add, add_mul, mul_add, mul_comm, mul_left_comm, mul_assoc] <;> ring

/-- The spectral covariance is obtained from the actual Bochner noise
integral, including every off-diagonal entry. -/
theorem qsiNoise_in_eigenbasis {mu : ℝ} (hmu : 0 < mu) (hl : mu < 3/2)
    (a b c t : ℝ) :
    qsiEigenPInv mu * qsiNoise mu t (qsiDiffusionMatrix a b c) *
      (qsiEigenPInv mu).transpose = qsiSpectralNoise mu a b c t := by
  rw [qsiNoise_eq_integral]
  have hc := qsiNoiseKernel_continuous mu (qsiDiffusionMatrix a b c)
  have hcomm := (matrix2CongruenceCLM (qsiEigenPInv mu)).intervalIntegral_comp_comm (μ := volume)
    (hc.intervalIntegrable 0 t)
  change (matrix2CongruenceCLM (qsiEigenPInv mu))
    (∫ u in (0:ℝ)..t, qsiXMatrix mu u * qsiDiffusionMatrix a b c *
      (qsiXMatrix mu u).transpose) = _
  rw [← hcomm]
  ext i j
  have hk : Continuous (fun u => qsiEigenPInv mu *
      (qsiXMatrix mu u * qsiDiffusionMatrix a b c * (qsiXMatrix mu u).transpose) *
        (qsiEigenPInv mu).transpose) :=
    (matrix2CongruenceCLM (qsiEigenPInv mu)).continuous.comp hc
  calc
    _ = ∫ u in (0:ℝ)..t, (qsiEigenPInv mu *
        (qsiXMatrix mu u * qsiDiffusionMatrix a b c * (qsiXMatrix mu u).transpose) *
          (qsiEigenPInv mu).transpose) i j :=
      matrix2_integral_entry _ hk 0 t i j
    _ = _ := by
      simp only [qsiEigen_noise_kernel hmu hl]
      rw [intervalIntegral.integral_const_mul]
      exact congrArg (fun z => qsiEigenDiffusion mu a b c i j * z)
        (qsiH_eq_integral (ne_of_lt (add_neg (qsiEigenvalue_neg hmu hl i)
          (qsiEigenvalue_neg hmu hl j))) t).symm

/-- Full finite-time noise reconstructed from its spectral integral. -/
theorem qsiNoise_spectral_formula {mu : ℝ} (hmu : 0 < mu) (hl : mu < 3/2)
    (a b c t : ℝ) :
    qsiNoise mu t (qsiDiffusionMatrix a b c) =
      qsiEigenbasis mu * qsiSpectralNoise mu a b c t * (qsiEigenbasis mu).transpose := by
  rw [← qsiNoise_in_eigenbasis hmu hl]
  have hp := qsiP_mul_PInv hmu hl
  calc
    _ = (qsiEigenbasis mu * qsiEigenPInv mu) *
        qsiNoise mu t (qsiDiffusionMatrix a b c) *
        (qsiEigenbasis mu * qsiEigenPInv mu).transpose := by simp [hp]
    _ = _ := by simp only [Mat2.transpose, Matrix.transpose_mul]; noncomm_ring

lemma qsiEigenPInv_det {mu : ℝ} (hmu : 0 < mu) (hl : mu < 3/2) :
    Matrix.det (qsiEigenPInv mu) = -1 / qsiGap mu := by
  have hg : qsiGap mu ≠ 0 := (qsiGap_properties hmu hl).1.ne'
  have hs : qsiLambdaSlow mu - qsiLambdaFast mu = qsiGap mu := qsi_lambda_difference mu
  simp [qsiEigenPInv, Mat2.ofEntries, Matrix.det_fin_two]
  field_simp [hg]
  nlinarith

lemma qsiEigenDiffusion_det {mu : ℝ} (hmu : 0 < mu) (hl : mu < 3/2)
    (a b c : ℝ) :
    Matrix.det (qsiEigenDiffusion mu a b c) =
      Matrix.det (qsiDiffusionMatrix a b c) / qsiGap mu ^ 2 := by
  simp only [qsiEigenDiffusion, Mat2.transpose, Matrix.det_mul, Matrix.det_transpose,
    qsiEigenPInv_det hmu hl]
  ring

lemma qsiEigenDiffusion_cross {mu : ℝ} (hmu : 0 < mu) (hl : mu < 3/2)
    (a b c : ℝ) :
    qsiEigenDiffusion mu a b c 0 1 =
      -(c + mu^2*a + 3*b) / qsiGap mu ^ 2 := by
  have hg : qsiGap mu ≠ 0 := (qsiGap_properties hmu hl).1.ne'
  have hp := qsi_lambda_product hmu hl
  have hs := qsi_lambda_sum mu
  simp [qsiEigenDiffusion, qsiEigenPInv, qsiDiffusionMatrix, Mat2.ofEntries,
    Mat2.transpose, Matrix.vecMul, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply]
  field_simp [hg]
  nlinarith [congrArg (fun z : ℝ => a*z) hp, congrArg (fun z : ℝ => b*z) hs]

lemma qsiEigenDiffusion_isSymm (mu a b c : ℝ) :
    (qsiEigenDiffusion mu a b c).IsSymm := by
  unfold Matrix.IsSymm
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qsiEigenDiffusion, qsiEigenPInv, qsiDiffusionMatrix, Mat2.ofEntries,
      Mat2.transpose, Matrix.vecMul, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply] <;> ring

/-- Two-scalar formula for det of the actual noise integral. No integration
identity, matrix exponential approximation, or determinant is assumed. -/
theorem qsiNoise_det_two_scalar {mu : ℝ} (hmu : 0 < mu) (hl : mu < 3/2)
    (a b c t : ℝ) :
    Matrix.det (qsiNoise mu t (qsiDiffusionMatrix a b c)) =
      Matrix.det (qsiDiffusionMatrix a b c) *
        qsiH (2*qsiLambdaSlow mu) t * qsiH (2*qsiLambdaFast mu) t +
      ((c+mu^2*a+3*b)^2 / qsiGap mu^2) *
        (qsiH (2*qsiLambdaSlow mu) t * qsiH (2*qsiLambdaFast mu) t -
          qsiH (-3) t^2) := by
  have hdet := qsiEigenDiffusion_det hmu hl a b c
  have hcross := qsiEigenDiffusion_cross hmu hl a b c
  have hsym := (qsiEigenDiffusion_isSymm mu a b c).apply 0 1
  have hg : qsiGap mu ≠ 0 := (qsiGap_properties hmu hl).1.ne'
  have hprod : qsiEigenDiffusion mu a b c 0 0 * qsiEigenDiffusion mu a b c 1 1 =
      Matrix.det (qsiDiffusionMatrix a b c) / qsiGap mu^2 +
        (qsiEigenDiffusion mu a b c 0 1)^2 := by
    rw [Matrix.det_fin_two, hsym] at hdet
    nlinarith
  have hspec := Matrix.det_fin_two (qsiSpectralNoise mu a b c t)
  simp only [qsiSpectralNoise, qsiEigenvalue_zero, qsiEigenvalue_one,
    ← two_mul, qsi_lambda_sum, add_comm (qsiLambdaFast mu) (qsiLambdaSlow mu), hsym] at hspec
  rw [qsiNoise_spectral_formula hmu hl]
  simp only [Mat2.transpose, Matrix.det_mul, Matrix.det_transpose, qsiEigenbasis_det]
  rw [hspec]
  calc
    _ = qsiGap mu^2 *
        ((qsiEigenDiffusion mu a b c 0 0 * qsiEigenDiffusion mu a b c 1 1) *
          qsiH (2*qsiLambdaSlow mu) t * qsiH (2*qsiLambdaFast mu) t -
          (qsiEigenDiffusion mu a b c 0 1)^2 * qsiH (-3) t^2) := by ring
    _ = _ := by rw [hprod, hcross]; field_simp [hg]; ring

end Mukanov

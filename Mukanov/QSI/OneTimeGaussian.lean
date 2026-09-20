import Mukanov.QSI.JointGaussian
import Mukanov.QSI.InputEnergy

namespace Mukanov
open MeasureTheory ProbabilityTheory Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

/-- Exact and slow field-noise rows in the same lag variable. -/
noncomputable def qsiOneTimeKernel (mu s : ℝ) : Mat2 :=
  Mat2.ofEntries
    (Real.sqrt mu * qsiXMatrix mu s 0 0)
    (Real.sqrt mu * qsiXMatrix mu s 0 1)
    (Real.sqrt mu * Real.exp (s*qsiLambdaSlow mu) * qsiEigenPInv mu 0 0)
    (Real.sqrt mu * Real.exp (s*qsiLambdaSlow mu) * qsiEigenPInv mu 0 1)

/-- Both input responses act on the same Hamiltonian-normalized input. -/
noncomputable def qsiOneTimeResponse (mu t : ℝ) : Mat2 :=
  fun p j => if p = 0 then qsiExactResponseRow mu t j else qsiSlowResponseRow mu t j

noncomputable def qsiOneTimeMean (mu t : ℝ) (d : EuclideanSpace ℝ Quad) :
    EuclideanSpace ℝ Quad :=
  WithLp.toLp 2 ![qsiExactFieldMean mu t d, qsiSlowFieldMean mu t d]

noncomputable def qsiOneTimeCovariance (mu t : ℝ) (C D : Mat2) : Mat2 :=
  finiteJointCovariance (qsiOneTimeResponse mu t) C D (qsiOneTimeKernel mu) t

noncomputable def qsiOneTimeJointLaw (mu t : ℝ) (d : EuclideanSpace ℝ Quad) (C D : Mat2) :
    Measure (EuclideanSpace ℝ Quad) :=
  multivariateGaussian (qsiOneTimeMean mu t d) (qsiOneTimeCovariance mu t C D)

lemma qsiOneTimeKernel_continuous (mu : ℝ) : Continuous (qsiOneTimeKernel mu) := by
  have hx := qsiXMatrix_continuous mu
  unfold qsiOneTimeKernel Mat2.ofEntries
  fun_prop

lemma qsiOneTimeNoiseKernel_continuous (mu : ℝ) (D : Mat2) :
    Continuous (fun s => qsiOneTimeKernel mu s * D * (qsiOneTimeKernel mu s).transpose) := by
  have h := qsiOneTimeKernel_continuous mu
  exact (h.mul continuous_const).mul h.matrix_transpose

theorem qsiOneTimeCovariance_posSemidef (mu : ℝ) {t : ℝ} (ht : 0 ≤ t)
    {C D : Mat2} (hC : C.PosSemidef) (hD : D.PosSemidef) :
    (qsiOneTimeCovariance mu t C D).PosSemidef :=
  finiteJointCovariance_posSemidef _ hC hD _ ht

/-- Difference variance is a linear functional of the complete joint covariance. -/
def covarianceDifferenceCLM : Mat2 →L[ℝ] ℝ where
  toFun C := C 0 0 + C 1 1 - C 0 1 - C 1 0
  map_add' A B := by simp; ring
  map_smul' r A := by simp; ring
  cont := by fun_prop

/-- The joint Gram covariance retains precisely the synchronous error kernel. -/
lemma covarianceDifference_congruence (R D : Mat2) :
    covarianceDifferenceCLM (R * D * R.transpose) =
      ∑ i, ∑ j, (R 0 i-R 1 i) * D i j * (R 0 j-R 1 j) := by
  simp [covarianceDifferenceCLM, Matrix.mul_apply, Matrix.transpose_apply,
    Fin.sum_univ_two, Mat2.transpose]
  ring

lemma qsiOneTimeKernel_difference (mu s : ℝ) (j : Quad) :
    qsiOneTimeKernel mu s 0 j - qsiOneTimeKernel mu s 1 j =
      qsiNoiseDifferenceRow mu s j := by
  fin_cases j <;> simp [qsiOneTimeKernel, qsiNoiseDifferenceRow, Mat2.ofEntries] <;> ring

/-- A genuine joint Gaussian covariance has the already derived slow-noise
error as its synchronous difference variance. This is not a free cost premise. -/
theorem qsiOneTimeNoise_difference (mu a b c t : ℝ) :
    covarianceDifferenceCLM
      (finiteNoiseGram (qsiDiffusionMatrix a b c) (qsiOneTimeKernel mu) t) =
      qsiSynchronousNoiseError mu a b c t := by
  have hc := qsiOneTimeNoiseKernel_continuous mu (qsiDiffusionMatrix a b c)
  have he := covarianceDifferenceCLM.intervalIntegral_comp_comm
    (μ := volume) (hc.intervalIntegrable 0 t)
  have he2 : covarianceDifferenceCLM
      (finiteNoiseGram (qsiDiffusionMatrix a b c) (qsiOneTimeKernel mu) t) =
      ∫ s in (0:ℝ)..t, covarianceDifferenceCLM
        (qsiOneTimeKernel mu s * qsiDiffusionMatrix a b c * (qsiOneTimeKernel mu s).transpose) := by
    simpa only [finiteNoiseGram, Mat2.transpose] using he.symm
  rw [he2]
  unfold qsiSynchronousNoiseError
  apply intervalIntegral.integral_congr
  intro s _
  simpa only [qsiOneTimeKernel_difference, Mat2.transpose] using
    covarianceDifference_congruence (qsiOneTimeKernel mu s) (qsiDiffusionMatrix a b c)

/-- The diagonal exact noise is the source quantity mu*Y_QQ, including the
same mu factor as the prescribed stationary normalization. -/
theorem qsiOneTimeNoise_exact_variance (mu t : ℝ) (D : Mat2) (hmu : 0 ≤ mu) :
    finiteNoiseGram D (qsiOneTimeKernel mu) t 0 0 = mu * qsiNoise mu t D 0 0 := by
  have he := matrix2_integral_entry _ (qsiOneTimeNoiseKernel_continuous mu D) 0 t 0 0
  have he2 : finiteNoiseGram D (qsiOneTimeKernel mu) t 0 0 =
      ∫ s in (0:ℝ)..t, (qsiOneTimeKernel mu s * D * (qsiOneTimeKernel mu s).transpose) 0 0 := by
    simpa only [finiteNoiseGram, Mat2.transpose] using he
  rw [he2]
  unfold qsiNoise
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s _
  have hr := Real.sq_sqrt hmu
  calc
    _ = Real.sqrt mu ^ 2 * (qsiXMatrix mu s * D * (qsiXMatrix mu s).transpose) 0 0 := by
      simp [qsiOneTimeKernel, Mat2.ofEntries, Matrix.mul_apply, Matrix.transpose_apply,
        Mat2.transpose, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
      ring
    _ = _ := by rw [hr]


end Mukanov

namespace Mukanov
open MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

/-- The exact field marginal of the constructed one-time joint Gaussian. -/
noncomputable def qsiExactFieldLaw (mu t : ℝ) (d : EuclideanSpace ℝ Quad) (C D : Mat2) :
    Measure ℝ := gaussianReal (qsiExactFieldMean mu t d)
      (qsiOneTimeCovariance mu t C D 0 0).toNNReal

/-- The slow field marginal of the same joint Gaussian, not a separately
sampled or independent-noise model. -/
noncomputable def qsiSlowFieldLaw (mu t : ℝ) (d : EuclideanSpace ℝ Quad) (C D : Mat2) :
    Measure ℝ := gaussianReal (qsiSlowFieldMean mu t d)
      (qsiOneTimeCovariance mu t C D 1 1).toNNReal

theorem qsiOneTimeJointLaw_exact_marginal (mu : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (d : EuclideanSpace ℝ Quad) {C D : Mat2} (hC : C.PosSemidef) (hD : D.PosSemidef) :
    Measure.map (fun x : EuclideanSpace ℝ Quad => x 0) (qsiOneTimeJointLaw mu t d C D) =
      qsiExactFieldLaw mu t d C D := by
  exact (measurePreserving_eval_multivariateGaussian
    (qsiOneTimeCovariance_posSemidef mu ht hC hD) (i := 0)).map_eq

theorem qsiOneTimeJointLaw_slow_marginal (mu : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (d : EuclideanSpace ℝ Quad) {C D : Mat2} (hC : C.PosSemidef) (hD : D.PosSemidef) :
    Measure.map (fun x : EuclideanSpace ℝ Quad => x 1) (qsiOneTimeJointLaw mu t d C D) =
      qsiSlowFieldLaw mu t d C D := by
  exact (measurePreserving_eval_multivariateGaussian
    (qsiOneTimeCovariance_posSemidef mu ht hC hD) (i := 1)).map_eq

lemma qsiOneTimeCovariance_difference (mu a b c t : ℝ) (C : Mat2) :
    covarianceDifferenceCLM (qsiOneTimeCovariance mu t C (qsiDiffusionMatrix a b c)) =
      rowCovariance (fun i => qsiExactResponseRow mu t i - qsiSlowResponseRow mu t i) C +
      qsiSynchronousNoiseError mu a b c t := by
  unfold qsiOneTimeCovariance finiteJointCovariance
  rw [map_add, qsiOneTimeNoise_difference]
  congr 1
  simpa [rowCovariance, qsiOneTimeResponse, Mat2.transpose] using
    covarianceDifference_congruence (qsiOneTimeResponse mu t) C

lemma qsi_response_mean_difference_sum (mu t : ℝ) (d : EuclideanSpace ℝ Quad) :
    qsiExactFieldMean mu t d - qsiSlowFieldMean mu t d =
      ∑ i, (qsiExactResponseRow mu t i - qsiSlowResponseRow mu t i) * d i := by
  simp [qsiExactFieldMean, qsiSlowFieldMean, Fin.sum_univ_two]
  ring

/-- Source-faithful one-time transport certificate: actual Gaussian laws,
a proved PSD joint covariance, a genuine coupling, and the input energy set. -/
theorem qsi_one_time_transport_upper
    (mu a b c : ℝ) {n t : ℝ} (ht : 0 ≤ t)
    {d : EuclideanSpace ℝ Quad} {C : Mat2} (hin : QSIInputAdmissible n d C)
    (hD : (qsiDiffusionMatrix a b c).PosSemidef) :
    (wasserstein2Sq
      (qsiExactFieldLaw mu t d C (qsiDiffusionMatrix a b c))
      (qsiSlowFieldLaw mu t d C (qsiDiffusionMatrix a b c))).toReal ≤
      (2*n+1) * ‖(WithLp.toLp 2 (qsiExactResponseRow mu t - qsiSlowResponseRow mu t) :
        EuclideanSpace ℝ Quad)‖^2 + qsiSynchronousNoiseError mu a b c t := by
  have hC := quantumCovariance_real_posSemidef hin.1
  have hcov := qsiOneTimeCovariance_posSemidef mu ht hC hD
  have h := gaussian_marginals_transport_upper (qsiOneTimeMean mu t d) hcov 0 1
  have hsym := (Matrix.isHermitian_iff_isSymm.mp hcov.isHermitian).apply 0 1
  have hdiff := qsiOneTimeCovariance_difference mu a b c t C
  change qsiOneTimeCovariance mu t C (qsiDiffusionMatrix a b c) 0 0 +
    qsiOneTimeCovariance mu t C (qsiDiffusionMatrix a b c) 1 1 -
    qsiOneTimeCovariance mu t C (qsiDiffusionMatrix a b c) 0 1 -
    qsiOneTimeCovariance mu t C (qsiDiffusionMatrix a b c) 1 0 = _ at hdiff
  rw [hsym] at hdiff
  have henergy := row_input_energy_bound hin
    (fun i => qsiExactResponseRow mu t i-qsiSlowResponseRow mu t i)
  rw [← qsi_response_mean_difference_sum] at henergy
  change (wasserstein2Sq
      (qsiExactFieldLaw mu t d C (qsiDiffusionMatrix a b c))
      (qsiSlowFieldLaw mu t d C (qsiDiffusionMatrix a b c))).toReal ≤ _ at h
  change (qsiExactFieldMean mu t d-qsiSlowFieldMean mu t d)^2 + _ ≤ _ at henergy
  change _ ≤ (2*n+1) *
    ‖(WithLp.toLp 2 (fun i => qsiExactResponseRow mu t i-qsiSlowResponseRow mu t i) :
      EuclideanSpace ℝ Quad)‖^2 + _
  dsimp [qsiOneTimeMean] at h
  linarith

/-- Normalization connects the genuine transport upper bound to the already
proved source coefficients and endpoint clock, without using a Bures definition. -/
theorem qsi_one_time_normalized_transport_upper
    (mu a b c : ℝ) {n t V : ℝ} (ht : 0 ≤ t) (hV : 0 < V)
    {d : EuclideanSpace ℝ Quad} {C : Mat2} (hin : QSIInputAdmissible n d C)
    (hD : (qsiDiffusionMatrix a b c).PosSemidef) :
    (wasserstein2Sq
      (qsiExactFieldLaw mu t d C (qsiDiffusionMatrix a b c))
      (qsiSlowFieldLaw mu t d C (qsiDiffusionMatrix a b c))).toReal / V ≤
      qsiActualSlowUpperSq mu n a b c V t := by
  exact div_le_div_of_nonneg_right (qsi_one_time_transport_upper mu a b c ht hin hD) hV.le

/-- The coherent lower witness now refers to the actual full and slow
one-time laws with their realized covariance, rather than free variances. -/
theorem qsi_one_time_coherent_lower {mu n : ℝ}
    (hmu : 0 < mu) (hl : mu < 3/2) (hn : 0 ≤ n) (t a b c : ℝ) :
    2*n*‖qsiFastVector mu‖^2 * Real.exp (2*qsiLambdaFast mu*t) ≤
      (wasserstein2Sq
        (qsiExactFieldLaw mu t (qsiCoherentVector mu n) vacuumCovariance (qsiDiffusionMatrix a b c))
        (qsiSlowFieldLaw mu t (qsiCoherentVector mu n) vacuumCovariance (qsiDiffusionMatrix a b c))).toReal :=
  qsi_coherent_gaussian_mean_lower hmu hl hn t _ _

end Mukanov

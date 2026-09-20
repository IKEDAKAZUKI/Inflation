import Mukanov.QSI.SynchronousCoupling
import Mukanov.QSI.SlowNoise

namespace Mukanov
open MeasureTheory ProbabilityTheory Set
open scoped MatrixOrder Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- The PSD order cone is closed also for real matrices. -/
private theorem realMatrix_isClosed_posSemidef :
    IsClosed {A : Matrix ι ι ℝ | A.PosSemidef} := by
  simp only [Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.IsHermitian,
    Set.setOf_and, Set.setOf_forall]
  apply IsClosed.inter
  · exact isClosed_eq (by fun_prop) continuous_id
  · apply isClosed_iInter
    intro x
    exact isClosed_le continuous_const (by fun_prop)

private def realMatrixClosedIci : ClosedIciTopology (Matrix ι ι ℝ) where
  isClosed_Ici A := by
    change IsClosed {B : Matrix ι ι ℝ | (B-A).PosSemidef}
    exact realMatrix_isClosed_posSemidef.preimage (continuous_id.sub continuous_const)

/-- Shared-noise covariance on a finite observation family. The same kernel
matrix occurs on both sides, so all cross correlations are retained. -/
noncomputable def finiteNoiseGram (D : Mat2) (K : ℝ → Matrix ι Quad ℝ) (T : ℝ) :
    Matrix ι ι ℝ := ∫ s in (0:ℝ)..T, K s * D * (K s).transpose

/-- Positivity is derived before a multivariate Gaussian is constructed. -/
theorem finiteNoiseGram_posSemidef {D : Mat2} (hD : D.PosSemidef)
    (K : ℝ → Matrix ι Quad ℝ) {T : ℝ} (hT : 0 ≤ T) :
    (finiteNoiseGram D K T).PosSemidef := by
  letI := realMatrixClosedIci (ι := ι)
  apply Matrix.nonneg_iff_posSemidef.mp
  unfold finiteNoiseGram
  rw [intervalIntegral.integral_of_le hT]
  apply integral_nonneg
  intro s
  have h := hD.mul_mul_conjTranspose_same (K s)
  change (K s * D * (K s).transpose - 0).PosSemidef
  simpa only [sub_zero, Matrix.conjTranspose_eq_transpose_of_trivial] using h

/-- Initial Gaussian uncertainty and shared driving noise are independent.
The observation covariance keeps the full response and shared-noise blocks. -/
noncomputable def finiteJointCovariance (R : Matrix ι Quad ℝ) (C D : Mat2)
    (K : ℝ → Matrix ι Quad ℝ) (T : ℝ) : Matrix ι ι ℝ :=
  R * C * R.transpose + finiteNoiseGram D K T

theorem finiteJointCovariance_posSemidef (R : Matrix ι Quad ℝ)
    {C D : Mat2} (hC : C.PosSemidef) (hD : D.PosSemidef)
    (K : ℝ → Matrix ι Quad ℝ) {T : ℝ} (hT : 0 ≤ T) :
    (finiteJointCovariance R C D K T).PosSemidef := by
  apply Matrix.PosSemidef.add
  · simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hC.mul_mul_conjTranspose_same R
  · exact finiteNoiseGram_posSemidef hD K hT

/-- Coordinates are continuous linear forms in the Euclidean topology. -/
lemma gaussian_coordinate_memLp (m : EuclideanSpace ℝ ι) (C : Matrix ι ι ℝ) (i : ι) :
    MemLp (fun x : EuclideanSpace ℝ ι => x i) 2 (multivariateGaussian m C) := by
  exact IsGaussian.memLp_dual _ (EuclideanSpace.proj i) 2 (by norm_num)

/-- Exact coordinate means of the genuine Gaussian law. -/
lemma gaussian_coordinate_mean (m : EuclideanSpace ℝ ι) (C : Matrix ι ι ℝ) (i : ι) :
    (∫ x : EuclideanSpace ℝ ι, x i ∂multivariateGaussian m C) = m i := by
  have h := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm
    (IsGaussian.integrable_fun_id (μ := multivariateGaussian m C))
  simpa [EuclideanSpace.proj, integral_id_multivariateGaussian] using h

/-- Every PSD joint covariance realizes its specified cross covariance,
including singular equal-time observations. -/
theorem finiteJointLaw_covariance (R : Matrix ι Quad ℝ) {C D : Mat2}
    (hC : C.PosSemidef) (hD : D.PosSemidef) (K : ℝ → Matrix ι Quad ℝ)
    {T : ℝ} (hT : 0 ≤ T) (m : EuclideanSpace ℝ ι) (i j : ι) :
    cov[fun x => x i, fun x => x j;
      multivariateGaussian m (finiteJointCovariance R C D K T)] =
      finiteJointCovariance R C D K T i j :=
  covariance_eval_multivariateGaussian (finiteJointCovariance_posSemidef R hC hD K hT) i j

/-- The L2 separation of two coordinates of a genuine joint Gaussian is its
mean separation plus the full covariance difference, not independent noise. -/
theorem gaussian_coordinate_difference_cost (m : EuclideanSpace ℝ ι)
    {C : Matrix ι ι ℝ} (hC : C.PosSemidef) (i j : ι) :
    (∫ x : EuclideanSpace ℝ ι, (x i - x j)^2 ∂multivariateGaussian m C) =
      (m i - m j)^2 + C i i + C j j - 2*C i j := by
  have hi := gaussian_coordinate_memLp m C i
  have hj := gaussian_coordinate_memLp m C j
  have hv := variance_eq_sub (hi.sub hj)
  rw [variance_sub hi hj, variance_eval_multivariateGaussian hC,
    variance_eval_multivariateGaussian hC, covariance_eval_multivariateGaussian hC] at hv
  simp only [Pi.pow_apply, Pi.sub_apply] at hv
  rw [integral_sub (hi.integrable (by norm_num)) (hj.integrable (by norm_num)),
    gaussian_coordinate_mean, gaussian_coordinate_mean] at hv
  linarith

/-- The exact and reduced one-time marginals of a PSD joint Gaussian have a
genuine synchronous transport bound retaining their cross covariance. -/
theorem gaussian_marginals_transport_upper (m : EuclideanSpace ℝ ι)
    {C : Matrix ι ι ℝ} (hC : C.PosSemidef) (i j : ι) :
    (wasserstein2Sq (gaussianReal (m i) (C i i).toNNReal)
      (gaussianReal (m j) (C j j).toNNReal)).toReal ≤
      (m i - m j)^2 + C i i + C j j - 2*C i j := by
  have h := wasserstein2Sq_synchronous_upper (multivariateGaussian m C)
    (fun x => x i) (fun x => x j) (by fun_prop) (by fun_prop)
    (gaussian_coordinate_memLp m C i) (gaussian_coordinate_memLp m C j)
  rw [(measurePreserving_eval_multivariateGaussian hC (i := i)).map_eq,
    (measurePreserving_eval_multivariateGaussian hC (i := j)).map_eq] at h
  simpa only [Real.norm_eq_abs, sq_abs, gaussian_coordinate_difference_cost m hC i j] using h

end Mukanov

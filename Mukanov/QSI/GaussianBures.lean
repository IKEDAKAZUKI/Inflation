import Mukanov.QSI.BuresMatrix2

namespace Mukanov
open MeasureTheory ProbabilityTheory
open scoped MatrixOrder Matrix.Norms.L2Operator

/-- The difference covariance of a feasible joint block is positive. -/
theorem gaussianBlock_difference_posSemidef {C D K : Mat2} (h : GaussianBlockFeasible C D K) :
    (C+D-K-Matrix.transpose K).PosSemidef := by
  let M : Matrix Quad (Quad ⊕ Quad) ℝ := Matrix.fromCols 1 (-1)
  have hp := h.mul_mul_conjTranspose_same M
  have he : M*Matrix.fromBlocks C K (Matrix.transpose K) D*Matrix.transpose M =
      C+D-K-Matrix.transpose K := by
    simp [M,Matrix.transpose_fromCols,Matrix.fromCols_mul_fromBlocks,
      Matrix.fromCols_mul_fromRows,Matrix.transpose_neg,Matrix.transpose_one]
    abel
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial,he] using hp

theorem gaussianBlock_cost_nonneg {C D K : Mat2} (h : GaussianBlockFeasible C D K)
    (m n : EuclideanSpace ℝ Quad) :
    0 ≤ ‖m-n‖^2+Matrix.trace C+Matrix.trace D-2*Matrix.trace K := by
  have ht := (gaussianBlock_difference_posSemidef h).trace_nonneg
  simp only [Matrix.trace_sub,Matrix.trace_add,Matrix.trace_transpose] at ht
  nlinarith [sq_nonneg ‖m-n‖]

/-- Exact Bures--Wasserstein value for every 2x2 PSD Gaussian marginal,
including zero-rank and rank-one covariance. The infimum is over all couplings. -/
theorem gaussian_bures_two_ennreal (m n : EuclideanSpace ℝ Quad)
    {C D : Mat2} (hC : C.PosSemidef) (hD : D.PosSemidef) :
    wasserstein2Sq (multivariateGaussian m C) (multivariateGaussian n D) =
      ENNReal.ofReal (‖m-n‖^2+Matrix.trace C+Matrix.trace D-2*buresFidelity2 C D) := by
  apply le_antisymm
  · obtain ⟨K,hK,htrace⟩ := bures_cross_trace_attained hC hD
    have h := wasserstein2Sq_le_cost (gaussianBlockCoupling m n C D K hK)
    rwa [gaussianCoupling_cost_crossCovariance hC hD,gaussianBlockCoupling_crossCovariance,htrace] at h
  · apply le_iInf
    intro c
    rw [gaussianCoupling_cost_crossCovariance hC hD]
    apply ENNReal.ofReal_le_ofReal
    have h := bures_cross_trace_le hC hD (couplingCrossCovariance_feasible hC hD c)
    linarith

theorem gaussian_bures_two_scalar (m n : EuclideanSpace ℝ Quad)
    {C D : Mat2} (hC : C.PosSemidef) (hD : D.PosSemidef) :
    (wasserstein2Sq (multivariateGaussian m C) (multivariateGaussian n D)).toReal =
      ‖m-n‖^2+Matrix.trace C+Matrix.trace D-
        2*Real.sqrt (Matrix.trace (C*D)+2*Real.sqrt (Matrix.det C*Matrix.det D)) := by
  have hn : 0 ≤ ‖m-n‖^2+Matrix.trace C+Matrix.trace D-2*buresFidelity2 C D := by
    obtain ⟨K,hK,htrace⟩ := bures_cross_trace_attained hC hD
    have h := gaussianBlock_cost_nonneg hK m n
    rwa [htrace] at h
  rw [gaussian_bures_two_ennreal m n hC hD,ENNReal.toReal_ofReal hn]
  rfl

/-- The original symmetric PSD sandwich Bures formula, derived from the
genuine transport infimum rather than installed as its definition. -/
theorem gaussian_bures_two (m n : EuclideanSpace ℝ Quad)
    {C D : Mat2} (hC : C.PosSemidef) (hD : D.PosSemidef) :
    (wasserstein2Sq (multivariateGaussian m C) (multivariateGaussian n D)).toReal =
      ‖m-n‖^2+Matrix.trace
        (C+D-(2:ℝ) • CFC.sqrt (CFC.sqrt D*C*CFC.sqrt D)) := by
  rw [gaussian_bures_two_scalar m n hC hD]
  have h := bures_fidelity_trace_sqrt hC hD
  unfold buresFidelity2 at h
  rw [h]
  simp only [Matrix.trace_sub,Matrix.trace_add,Matrix.trace_smul,smul_eq_mul]
  ring

/-- The optimum is attained by a genuine Gaussian probability coupling.
Neither existence nor Gaussian optimality is an assumption. -/
theorem gaussian_bures_two_optimal_coupling (m n : EuclideanSpace ℝ Quad)
    {C D : Mat2} (hC : C.PosSemidef) (hD : D.PosSemidef) :
    ∃ c : ProbabilityCoupling (multivariateGaussian m C) (multivariateGaussian n D),
      IsGaussian c.joint ∧ quadraticCouplingCost c =
        wasserstein2Sq (multivariateGaussian m C) (multivariateGaussian n D) := by
  obtain ⟨K,hK,htrace⟩ := bures_cross_trace_attained hC hD
  refine ⟨gaussianBlockCoupling m n C D K hK,inferInstance,?_⟩
  rw [gaussianCoupling_cost_crossCovariance hC hD,gaussianBlockCoupling_crossCovariance,
    htrace,gaussian_bures_two_ennreal m n hC hD]

end Mukanov

import Mukanov.QSI.JointGaussian

namespace Mukanov
open MeasureTheory ProbabilityTheory

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ]

/-- Coordinate selection in the actual Euclidean topology, including repeated
coordinates. No nonsingularity assumption is imposed. -/
def gaussianSelectCLM (sel : κ → ι) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ where
  toFun x := WithLp.toLp 2 (fun j => x (sel j))
  map_add' x y := by ext j; rfl
  map_smul' r x := by ext j; rfl
  cont := by fun_prop

lemma gaussianSelect_mean (m : EuclideanSpace ℝ ι) (C : Matrix ι ι ℝ) (sel : κ → ι) :
    (∫ x, id x ∂(multivariateGaussian m C).map (gaussianSelectCLM sel)) =
      gaussianSelectCLM sel m := by
  have h := ContinuousLinearMap.integral_id_map
    (IsGaussian.integrable_id (μ := multivariateGaussian m C)) (gaussianSelectCLM sel)
  simpa only [id_eq, integral_id_multivariateGaussian] using h

lemma gaussianSelect_covariance (m : EuclideanSpace ℝ ι) {C : Matrix ι ι ℝ}
    (hC : C.PosSemidef) (sel : κ → ι) (x y : EuclideanSpace ℝ κ) :
    covarianceBilin ((multivariateGaussian m C).map (gaussianSelectCLM sel)) x y =
      ∑ i, ∑ j, x i * y j * C (sel i) (sel j) := by
  have h := covarianceBilin_apply_pi
    (fun j => gaussian_coordinate_memLp m C (sel j)) x y
  change covarianceBilin ((multivariateGaussian m C).map
    (fun z => WithLp.toLp 2 (fun j => z (sel j)))) x y = _
  simpa only [covariance_eval_multivariateGaussian hC] using h

/-- Marginalization is an equality of actual probability measures with the
source mean and covariance, not just a formal covariance assignment. -/
theorem multivariateGaussian_map_select (m : EuclideanSpace ℝ ι) {C : Matrix ι ι ℝ}
    (hC : C.PosSemidef) (sel : κ → ι) :
    (multivariateGaussian m C).map (gaussianSelectCLM sel) =
      multivariateGaussian (gaussianSelectCLM sel m) (C.submatrix sel sel) := by
  apply Measure.ext_of_charFun
  ext x
  rw [IsGaussian.charFun_eq', charFun_multivariateGaussian (hC.submatrix sel),
    gaussianSelect_mean, gaussianSelect_covariance m hC sel]
  congr 2
  apply congrArg (fun z : ℝ => (z : ℂ)/2)
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Cost of the common-sample coordinate projections. Each cross covariance
is retained, even if the observed covariance is singular. -/
lemma gaussianSelect_cost (m : EuclideanSpace ℝ ι) {C : Matrix ι ι ℝ}
    (hC : C.PosSemidef) (sel other : κ → ι) :
    (∫ x : EuclideanSpace ℝ ι,
      ‖gaussianSelectCLM sel x - gaussianSelectCLM other x‖^2 ∂multivariateGaussian m C) =
      ∑ j, ((m (sel j)-m (other j))^2 + C (sel j) (sel j) + C (other j) (other j) -
        2*C (sel j) (other j)) := by
  have hp (x : EuclideanSpace ℝ ι) :
      ‖gaussianSelectCLM sel x-gaussianSelectCLM other x‖^2 =
        ∑ j, (x (sel j)-x (other j))^2 := by
    simp [PiLp.norm_sq_eq_of_L2, gaussianSelectCLM, Real.norm_eq_abs, sq_abs]
  simp only [hp]
  have hi (j : κ) : Integrable (fun x : EuclideanSpace ℝ ι =>
      (x (sel j)-x (other j))^2) (multivariateGaussian m C) :=
    ((gaussian_coordinate_memLp m C (sel j)).sub
      (gaussian_coordinate_memLp m C (other j))).integrable_sq
  rw [integral_finset_sum Finset.univ (fun j _ => hi j)]
  exact Finset.sum_congr rfl (fun j _ => gaussian_coordinate_difference_cost m hC (sel j) (other j))

/-- Genuine finite-dimensional Wasserstein upper bound from the constructed
joint Gaussian coupling. This is not the Bures closed-form identity. -/
theorem gaussianSelect_transport_upper (m : EuclideanSpace ℝ ι) {C : Matrix ι ι ℝ}
    (hC : C.PosSemidef) (sel other : κ → ι) :
    (wasserstein2Sq
      (multivariateGaussian (gaussianSelectCLM sel m) (C.submatrix sel sel))
      (multivariateGaussian (gaussianSelectCLM other m) (C.submatrix other other))).toReal ≤
      ∑ j, ((m (sel j)-m (other j))^2 + C (sel j) (sel j) + C (other j) (other j) -
        2*C (sel j) (other j)) := by
  have h2 := IsGaussian.memLp_two_id (μ := multivariateGaussian m C)
  have h := wasserstein2Sq_synchronous_upper (multivariateGaussian m C)
    (gaussianSelectCLM sel) (gaussianSelectCLM other) (by fun_prop) (by fun_prop)
    (h2.continuousLinearMap_comp (gaussianSelectCLM sel))
    (h2.continuousLinearMap_comp (gaussianSelectCLM other))
  rw [multivariateGaussian_map_select m hC sel,
    multivariateGaussian_map_select m hC other, gaussianSelect_cost m hC sel other] at h
  exact h

end Mukanov

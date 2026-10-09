import Mukanov.QSI.ObservationEnergy
import Mukanov.QSI.GaussianProjections

namespace Mukanov
open MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

abbrev ComparisonIndex (ι : Type*) := ι × Quad
def comparisonSelect (p : Quad) (i : ι) : ComparisonIndex ι := (i,p)

def comparisonResponse (R : Matrix (ComparisonIndex ι) Quad ℝ) : Matrix ι Quad ℝ :=
  fun i j => R (i,0) j-R (i,1) j

noncomputable def comparisonCovariance (R : Matrix (ComparisonIndex ι) Quad ℝ)
    (C : Mat2) (N : Matrix (ComparisonIndex ι) (ComparisonIndex ι) ℝ) :=
  R*C*Matrix.transpose R+N

noncomputable def comparisonNoiseCost (N : Matrix (ComparisonIndex ι) (ComparisonIndex ι) ℝ) : ℝ :=
  ∑ i, (N (i,0) (i,0)+N (i,1) (i,1)-N (i,0) (i,1)-N (i,1) (i,0))

noncomputable def finiteObservationLaw (R : Matrix (ComparisonIndex ι) Quad ℝ)
    (d : EuclideanSpace ℝ Quad) (C : Mat2)
    (N : Matrix (ComparisonIndex ι) (ComparisonIndex ι) ℝ) (p : Quad) :
    Measure (EuclideanSpace ℝ ι) :=
  multivariateGaussian (gaussianSelectCLM (comparisonSelect p) (observationMatrixCLM R d))
    ((comparisonCovariance R C N).submatrix (comparisonSelect p) (comparisonSelect p))

lemma comparisonCovariance_posSemidef (R : Matrix (ComparisonIndex ι) Quad ℝ)
    {C : Mat2} {N : Matrix (ComparisonIndex ι) (ComparisonIndex ι) ℝ}
    (hC : C.PosSemidef) (hN : N.PosSemidef) : (comparisonCovariance R C N).PosSemidef := by
  apply Matrix.PosSemidef.add _ hN
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hC.mul_mul_conjTranspose_same R

lemma comparisonNoiseCost_eq (N : Matrix (ComparisonIndex ι) (ComparisonIndex ι) ℝ)
    (hN : N.PosSemidef) :
    comparisonNoiseCost N = ∑ i, (N (i,0) (i,0)+N (i,1) (i,1)-2*N (i,0) (i,1)) := by
  apply Finset.sum_congr rfl
  intro i _
  have h := (Matrix.isHermitian_iff_isSymm.mp hN.isHermitian).apply (i,0) (i,1)
  rw [h]
  ring

/-- Shared covariance cost separates the original input second moment and
the actual noise difference, before any norm bound is applied. -/
lemma comparison_gaussian_cost_identity (R : Matrix (ComparisonIndex ι) Quad ℝ)
    (d : EuclideanSpace ℝ Quad) {C : Mat2} (hC : C.PosSemidef)
    {N : Matrix (ComparisonIndex ι) (ComparisonIndex ι) ℝ} (hN : N.PosSemidef) :
    (∑ i, ((observationMatrixCLM R d (i,0)-observationMatrixCLM R d (i,1))^2+
      comparisonCovariance R C N (i,0) (i,0)+comparisonCovariance R C N (i,1) (i,1)-
      2*comparisonCovariance R C N (i,0) (i,1))) =
      Matrix.trace (comparisonResponse R*C*Matrix.transpose (comparisonResponse R))+
      ‖observationMatrixCLM (comparisonResponse R) d‖^2+comparisonNoiseCost N := by
  have hc := (Matrix.isHermitian_iff_isSymm.mp hC.isHermitian).apply 0 1
  rw [comparisonNoiseCost_eq N hN]
  calc
    _ = ∑ i, ((observationMatrixCLM (comparisonResponse R) d i)^2+
      (comparisonResponse R*C*Matrix.transpose (comparisonResponse R)) i i+
      (N (i,0) (i,0)+N (i,1) (i,1)-2*N (i,0) (i,1))) := by
      apply Finset.sum_congr rfl
      intro i _
      simp [comparisonCovariance,comparisonResponse,observationMatrixCLM_apply,
        Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_two,hc]
      ring
    _ = _ := by
      simp [Matrix.trace,PiLp.norm_sq_eq_of_L2,Real.norm_eq_abs,sq_abs,Finset.sum_add_distrib]
      ring

/-- The finite-observation source certificate with the true spectral norm.
It covers all allowed inputs and all finite numbers of observations. -/
theorem finiteObservation_transport_upper (R : Matrix (ComparisonIndex ι) Quad ℝ)
    {n : ℝ} {d : EuclideanSpace ℝ Quad} {C : Mat2}
    (hin : QSIInputAdmissible n d C)
    {N : Matrix (ComparisonIndex ι) (ComparisonIndex ι) ℝ} (hN : N.PosSemidef) :
    (wasserstein2Sq (finiteObservationLaw R d C N 0) (finiteObservationLaw R d C N 1)).toReal ≤
      (2*n+1)*‖observationMatrixCLM (comparisonResponse R)‖^2+comparisonNoiseCost N := by
  have hC := quantumCovariance_real_posSemidef hin.1
  have h := gaussianSelect_transport_upper (observationMatrixCLM R d)
    (comparisonCovariance_posSemidef R hC hN) (comparisonSelect 0) (comparisonSelect 1)
  change (wasserstein2Sq (finiteObservationLaw R d C N 0) (finiteObservationLaw R d C N 1)).toReal ≤ _ at h
  simp only [comparisonSelect] at h
  rw [comparison_gaussian_cost_identity R d hC hN] at h
  have he := observationMatrix_admissible_energy (comparisonResponse R) hin
  linarith

/-- Frobenius relaxation is a separate inequality. It is not asserted to be
an equality for arbitrary leading/matched response differences. -/
theorem finiteObservation_transport_row_upper (R : Matrix (ComparisonIndex ι) Quad ℝ)
    {n : ℝ} (hn : 0 ≤ n) {d : EuclideanSpace ℝ Quad} {C : Mat2}
    (hin : QSIInputAdmissible n d C)
    {N : Matrix (ComparisonIndex ι) (ComparisonIndex ι) ℝ} (hN : N.PosSemidef) :
    (wasserstein2Sq (finiteObservationLaw R d C N 0) (finiteObservationLaw R d C N 1)).toReal ≤
      (2*n+1)*(∑ i, ‖(WithLp.toLp 2 (comparisonResponse R i) : EuclideanSpace ℝ Quad)‖^2)+
        comparisonNoiseCost N := by
  have h := finiteObservation_transport_upper R hin hN
  have he := mul_le_mul_of_nonneg_left (observationMatrixCLM_le_row_sum (comparisonResponse R))
    (show (0:ℝ) ≤ 2*n+1 by positivity)
  linarith

end Mukanov

namespace Mukanov
open MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

noncomputable def finiteObservationJointLaw (R : Matrix (ComparisonIndex ι) Quad ℝ)
    (d : EuclideanSpace ℝ Quad) (C : Mat2)
    (N : Matrix (ComparisonIndex ι) (ComparisonIndex ι) ℝ) :=
  multivariateGaussian (observationMatrixCLM R d) (comparisonCovariance R C N)

/-- Both finite laws are literal coordinate marginals of one and the same
2J-dimensional shared Gaussian measure. -/
theorem finiteObservationJointLaw_marginal (R : Matrix (ComparisonIndex ι) Quad ℝ)
    (d : EuclideanSpace ℝ Quad) {C : Mat2}
    {N : Matrix (ComparisonIndex ι) (ComparisonIndex ι) ℝ}
    (hC : C.PosSemidef) (hN : N.PosSemidef) (p : Quad) :
    (finiteObservationJointLaw R d C N).map (gaussianSelectCLM (comparisonSelect p)) =
      finiteObservationLaw R d C N p :=
  multivariateGaussian_map_select _ (comparisonCovariance_posSemidef R hC hN) _

end Mukanov

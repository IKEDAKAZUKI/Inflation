import Mukanov.QSI.BoundarySourceCertificate
import Mukanov.QSI.StochasticAccuracy
import Mukanov.QSI.BoundaryBenchmark
import Mukanov.QSI.GaussianBures
import Mukanov.QSI.GaussianRealWasserstein

namespace Mukanov
open MeasureTheory ProbabilityTheory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable def qsiObservedMean (mu u h : ℝ) (d : EuclideanSpace ℝ Quad)
    (p : Quad) : EuclideanSpace ℝ Quad :=
  gaussianSelectCLM (qsiProtocolSelect p) (qsiTwoTimeMean mu u h d)
noncomputable def qsiObservedCovariance (mu u h : ℝ) (C D : Mat2) (p : Quad) : Mat2 :=
  (qsiTwoTimeCovariance mu u h C D).submatrix (qsiProtocolSelect p) (qsiProtocolSelect p)

/-- Original bivariate source laws now obey the exact Bures identity.
The coincident-time case is included because the covariances need only be PSD. -/
theorem qsi_bivariate_bures_formula (mu : ℝ) {u h : ℝ} (hu : 0 ≤ u) (hh : 0 ≤ h)
    (d : EuclideanSpace ℝ Quad) {C D : Mat2} (hC : C.PosSemidef) (hD : D.PosSemidef) :
    (wasserstein2Sq (qsiTwoTimeFieldLaw mu u h d C D 0)
      (qsiTwoTimeFieldLaw mu u h d C D 1)).toReal =
      ‖qsiObservedMean mu u h d 0-qsiObservedMean mu u h d 1‖^2+
      Matrix.trace (qsiObservedCovariance mu u h C D 0+qsiObservedCovariance mu u h C D 1-
        (2:ℝ) • CFC.sqrt (CFC.sqrt (qsiObservedCovariance mu u h C D 1)*
          qsiObservedCovariance mu u h C D 0*CFC.sqrt (qsiObservedCovariance mu u h C D 1))) := by
  have hp := qsiTwoTimeCovariance_posSemidef mu hu hh hC hD
  exact gaussian_bures_two _ _ (hp.submatrix (qsiProtocolSelect 0)) (hp.submatrix (qsiProtocolSelect 1))

/-- The computational scalar form is also proved for the actual source laws.
No square root of the generally nonsymmetric product C*D is used. -/
theorem qsi_bivariate_bures_scalar (mu : ℝ) {u h : ℝ} (hu : 0 ≤ u) (hh : 0 ≤ h)
    (d : EuclideanSpace ℝ Quad) {C D : Mat2} (hC : C.PosSemidef) (hD : D.PosSemidef) :
    (wasserstein2Sq (qsiTwoTimeFieldLaw mu u h d C D 0)
      (qsiTwoTimeFieldLaw mu u h d C D 1)).toReal =
      ‖qsiObservedMean mu u h d 0-qsiObservedMean mu u h d 1‖^2+
      Matrix.trace (qsiObservedCovariance mu u h C D 0)+
      Matrix.trace (qsiObservedCovariance mu u h C D 1)-
      2*Real.sqrt (Matrix.trace (qsiObservedCovariance mu u h C D 0*qsiObservedCovariance mu u h C D 1)+
        2*Real.sqrt (Matrix.det (qsiObservedCovariance mu u h C D 0)*
          Matrix.det (qsiObservedCovariance mu u h C D 1))) := by
  have hp := qsiTwoTimeCovariance_posSemidef mu hu hh hC hD
  exact gaussian_bures_two_scalar _ _ (hp.submatrix (qsiProtocolSelect 0)) (hp.submatrix (qsiProtocolSelect 1))

/-- Exact one-time source distance; zero covariance needs no separate limit. -/
theorem qsi_one_time_wasserstein_exact (mu t : ℝ) (d : EuclideanSpace ℝ Quad) (C D : Mat2) :
    (wasserstein2Sq (qsiExactFieldLaw mu t d C D) (qsiSlowFieldLaw mu t d C D)).toReal =
      (qsiExactFieldMean mu t d-qsiSlowFieldMean mu t d)^2+
      (Real.sqrt ((qsiOneTimeCovariance mu t C D 0 0).toNNReal : ℝ)-
        Real.sqrt ((qsiOneTimeCovariance mu t C D 1 1).toNNReal : ℝ))^2 :=
  gaussianReal_wasserstein_exact _ _ _ _

end Mukanov

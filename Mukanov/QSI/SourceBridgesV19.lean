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

/-- The four fixed-time analytic inequalities are no longer hypotheses here:
they follow from a finite rational certificate on the normalized (s,q) box.
Identifying the actual Hankel amplitudes with this box is NOT asserted. -/
theorem qsiBoundaryFixedTimeBounds (s q : ℝ)
    (hs : RationalBound (46579622/100000) (46579623/100000) s)
    (hq : RationalBound (-10956191/1000000) (-10956190/1000000) q) :
    QSIReviewFixedTimeBounds (3*s) (3*q) (3*(q^2+1/4)/s) := by
  have hspos : 0 < s := by linarith [hs.1]
  obtain ⟨hV,hdec,hU,hW1,hW3,hL⟩ := qsiBoundaryBenchmark_enclosures s q hs hq
  refine ⟨qsiBoundaryDiffusion_cp hspos q,?_,hU,hW1,hW3,?_⟩
  · convert hdec using 1 <;> norm_num [qsiSlowA,qsiSlowB]
  · convert hL using 1 <;> norm_num [qsiCoherentLowerSq]

/-- The previously conditional clock theorem is now supplied by the verified
finite box certificate, not by four independent assumed decimal bounds. -/
theorem qsiBoundaryBox_orderings (s q : ℝ)
    (hs : RationalBound (46579622/100000) (46579623/100000) s)
    (hq : RationalBound (-10956191/1000000) (-10956190/1000000) q) :
    ∃ T > 0, qsiEBWitness (1/5) (3*s) (3*q) (3*(q^2+1/4)/s) T=0 ∧
      qsiSourceAccuracyTime (1/5) 1 (3*s) (3*q) (3*(q^2+1/4)/s)
        (qsiStationaryFieldVariance (1/5) (3*s) (3*q) (3*(q^2+1/4)/s)) 15 (1/1000) ≤
        ENNReal.ofReal (1/10 : ℝ) ∧ (1/10 : ℝ)<T ∧ T<(3/10 : ℝ) ∧
      ENNReal.ofReal (3/10 : ℝ) ≤
        qsiSourceAccuracyTime (1/5) 10 (3*s) (3*q) (3*(q^2+1/4)/s)
          (qsiStationaryFieldVariance (1/5) (3*s) (3*q) (3*(q^2+1/4)/s)) 15 (1/1000) :=
  qsi_review_fixed_time_orderings (qsiBoundaryFixedTimeBounds s q hs hq)

/-- Exact signed shell normalization plus the two amplitude enclosures feeds
the original source theorem. The hypotheses are precisely the remaining
special-function obligations, not a substitute Hankel model. -/
theorem qsiSignedShell_fixedTimeBounds {phi pi : ℂ}
    (hW : (star phi*pi).im=(-1/2:ℝ))
    (hs : RationalBound (46579622/100000) (46579623/100000) (Complex.normSq phi))
    (hq : RationalBound (-10956191/1000000) (-10956190/1000000) (star phi*pi).re) :
    QSIReviewFixedTimeBounds (qsiShellQQ phi) (qsiShellQP phi pi) (qsiShellPP pi) := by
  have h := qsiBoundaryFixedTimeBounds (Complex.normSq phi) (star phi*pi).re hs hq
  simpa only [qsiShellQQ,qsiShellQP,qsiShellPP,qsiShell_momentum_normSq hW,mul_div_assoc] using h

/-- Non-vacuity regression for the chart certificate. This rational chart
point is explicitly auxiliary; it is not labeled as the physical Hankel point. -/
theorem qsiBoundary_auxiliary_rational_instance :
    QSIReviewFixedTimeBounds (3*(93159245/200000)) (3*(-21912381/2000000))
      (3*((-21912381/2000000)^2+1/4)/(93159245/200000)) := by
  exact qsiBoundaryFixedTimeBounds _ _ (by constructor <;> norm_num) (by constructor <;> norm_num)

end Mukanov

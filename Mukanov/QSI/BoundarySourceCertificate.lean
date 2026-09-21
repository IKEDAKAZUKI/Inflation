import Mukanov.QSI.StochasticAccuracy
import Mukanov.QSI.BoundaryBenchmark

namespace Mukanov
open MeasureTheory ProbabilityTheory
open scoped ComplexOrder Matrix.Norms.L2Operator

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

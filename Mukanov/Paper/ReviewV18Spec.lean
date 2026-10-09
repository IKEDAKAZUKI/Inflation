import Mukanov.QSI.StochasticAccuracy
import Mukanov.QSI.JointLawCovariances

/-! Independent source-facing type checks for the probability bridge.
No numerical certificate is constructed in this file. In particular, the
Gaussian witness is not relabeled as an all-reference operator EB theorem.
-/
namespace Mukanov.PaperSpecV18
open MeasureTheory ProbabilityTheory Set
open scoped ComplexOrder Matrix.Norms.L2Operator

/-- The source input set, actual one/two-time laws, microscopic CP and the
stationary normalization suffice for a genuine bivariate transport bound. -/
def ActualBivariateTransport : Prop :=
  ∀ (mu n a b c u v : ℝ) (d : EuclideanSpace ℝ Quad) (C : Mat2),
    0 < mu → mu < 3/2 → 0 ≤ u → u ≤ v → QSIInputAdmissible n d C →
    (qsiInfinitesimalCP (qsiDiffusionMatrix a b c)).PosSemidef →
    (wasserstein2Sq
      (qsiTwoTimeFieldLaw mu u (v-u) d C (qsiDiffusionMatrix a b c) 0)
      (qsiTwoTimeFieldLaw mu u (v-u) d C (qsiDiffusionMatrix a b c) 1)).toReal /
        (2*qsiStationaryFieldVariance mu a b c) ≤
    (qsiActualSlowUpperSq mu n a b c (qsiStationaryFieldVariance mu a b c) u +
      qsiActualSlowUpperSq mu n a b c (qsiStationaryFieldVariance mu a b c) v)/2

theorem actualBivariateTransport_checked : ActualBivariateTransport := by
  intro mu n a b c u v d C hmu hl hu huv hin hCP
  have h := qsi_two_time_normalized_transport_upper mu a b c hu (sub_nonneg.mpr huv)
    (qsiStationaryFieldVariance_pos hmu hl hCP) hin (qsi_diffusion_real_posSemidef hCP)
  simpa only [add_sub_cancel] using h

/-- The continuous-window and full-input supremum is controlled and the
original upper-certified infimum clock is bounded. Infinity remains allowed. -/
def ActualSourceAccuracy : Prop :=
  ∀ mu n a b c N M eta : ℝ, 0 < mu → mu < 3/2 → 0 ≤ n →
    N ∈ Icc 0 M → 0 ≤ eta →
    (qsiInfinitesimalCP (qsiDiffusionMatrix a b c)).PosSemidef →
    qsiActualSlowUpperSq mu n a b c (qsiStationaryFieldVariance mu a b c) N ≤ eta^2 →
    qsiActualSlowUpperSq mu n a b c (qsiStationaryFieldVariance mu a b c) M ≤ eta^2 →
    qsiTrueDiscrepancy mu n a b c (qsiStationaryFieldVariance mu a b c) N M ≤ eta ∧
    qsiSourceAccuracyTime mu n a b c (qsiStationaryFieldVariance mu a b c) M eta ≤ ENNReal.ofReal N

theorem actualSourceAccuracy_checked : ActualSourceAccuracy := by
  intro mu n a b c N M eta hmu hl hn hN he hCP hleft hright
  exact qsi_stationary_accuracy_from_endpoints hmu hl hn hN he hCP hleft hright

/-- The lower witness uses the true coherent marginal, not an upper-bound
failure. Its numerical value is not supplied by this specification. -/
def ActualCoherentReverseCertificate : Prop :=
  ∀ mu n a b c t M eta : ℝ, 0 < mu → mu < 3/2 → 0 ≤ n →
    0 ≤ t → t ≤ M → 0 ≤ eta →
    (qsiInfinitesimalCP (qsiDiffusionMatrix a b c)).PosSemidef →
    qsiEBWitness mu a b c t < 0 →
    eta^2 < qsiCoherentLowerSq mu n (qsiStationaryFieldVariance mu a b c) t →
    ∃ T > 0, qsiEBWitness mu a b c T = 0 ∧ T < t ∧
      ENNReal.ofReal t ≤ qsiSourceAccuracyTime mu n a b c (qsiStationaryFieldVariance mu a b c) M eta

theorem actualCoherentReverseCertificate_checked : ActualCoherentReverseCertificate := by
  intro mu n a b c t M eta hmu hl hn ht htM he hCP hw hfail
  exact qsi_fixed_reverse_certificate hmu hl hn ht htM he hCP hw hfail

/-- Explicitly conditional: no instance of the four numerical enclosures is
silently inserted as an axiom, typeclass, opaque declaration or assumption. -/
def ConditionalReviewOrdering : Prop :=
  ∀ a b c : ℝ, QSIReviewFixedTimeBounds a b c →
    ∃ T > 0, qsiEBWitness (1/5) a b c T = 0 ∧
      qsiSourceAccuracyTime (1/5) 1 a b c (qsiStationaryFieldVariance (1/5) a b c) 15 (1/1000) ≤
        ENNReal.ofReal (1/10 : ℝ) ∧ (1/10 : ℝ) < T ∧ T < (3/10 : ℝ) ∧
      ENNReal.ofReal (3/10 : ℝ) ≤
        qsiSourceAccuracyTime (1/5) 10 a b c (qsiStationaryFieldVariance (1/5) a b c) 15 (1/1000)

theorem conditionalReviewOrdering_checked : ConditionalReviewOrdering := by
  intro a b c h
  exact qsi_review_fixed_time_orderings h

end Mukanov.PaperSpecV18

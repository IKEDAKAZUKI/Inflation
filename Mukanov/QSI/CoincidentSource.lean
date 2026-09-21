import Mukanov.QSI.StochasticAccuracy
import Mukanov.QSI.DiagonalTransport

namespace Mukanov
open MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

lemma qsiTwoTimeResponse_coincident (mu u : ℝ) :
    qsiTwoTimeResponse mu u 0 = (qsiOneTimeResponse mu u).submatrix Prod.snd id := by
  ext i j
  simp [qsiTwoTimeResponse,qsiObservationTime,Matrix.submatrix_apply]

lemma qsiTwoTimeEarlyKernel_coincident (mu s : ℝ) :
    qsiTwoTimeEarlyKernel mu 0 s = (qsiOneTimeKernel mu s).submatrix Prod.snd id := by
  ext i j
  simp [qsiTwoTimeEarlyKernel,Matrix.submatrix_apply]

/-- Zero separation duplicates the same joint covariance, not two independent
samples of a Gaussian with the same marginal variance. -/
theorem qsiTwoTimeCovariance_coincident (mu u : ℝ) (C D : Mat2) :
    qsiTwoTimeCovariance mu u 0 C D =
      (qsiOneTimeCovariance mu u C D).submatrix Prod.snd Prod.snd := by
  unfold qsiTwoTimeCovariance qsiOneTimeCovariance finiteJointCovariance
  simp only [Matrix.submatrix_add,Pi.add_apply]
  rw [covariance_congruence_submatrix,
    finiteNoiseGram_submatrix D (qsiOneTimeKernel_continuous mu)]
  simp only [qsiTwoTimeResponse_coincident,qsiTwoTimeEarlyKernel_coincident]
  simp [finiteNoiseGram,qsiTwoTimeEarlyKernel_coincident]

lemma qsiTwoTimeMean_coincident (mu u : ℝ) (d : EuclideanSpace ℝ Quad) :
    qsiTwoTimeMean mu u 0 d=gaussianSelectCLM Prod.snd (qsiOneTimeMean mu u d) := by
  ext i
  simp [qsiTwoTimeMean,qsiObservationTime,gaussianSelectCLM]

/-- Equality of actual probability measures at a repeated observation time. -/
theorem qsiTwoTimeJointLaw_coincident (mu : ℝ) {u : ℝ} (hu : 0 ≤ u)
    (d : EuclideanSpace ℝ Quad) {C D : Mat2} (hC : C.PosSemidef) (hD : D.PosSemidef) :
    qsiTwoTimeJointLaw mu u 0 d C D =
      (qsiOneTimeJointLaw mu u d C D).map (gaussianSelectCLM (Prod.snd : QSIJointIndex → Quad)) := by
  rw [qsiOneTimeJointLaw,multivariateGaussian_map_select _
    (qsiOneTimeCovariance_posSemidef mu hu hC hD)]
  unfold qsiTwoTimeJointLaw
  rw [qsiTwoTimeMean_coincident,qsiTwoTimeCovariance_coincident]

lemma qsi_protocol_repeat_select (p : Quad) :
    (gaussianSelectCLM (qsiProtocolSelect p)) ∘
      (gaussianSelectCLM (Prod.snd : QSIJointIndex → Quad)) =
        diagonalObservation ∘ (fun x : EuclideanSpace ℝ Quad => x p) := by
  funext x
  ext i
  fin_cases i <;> rfl

/-- Each two-time protocol law at u=v is a diagonal push of its original
one-time law, retaining the exact singular covariance. -/
theorem qsiTwoTimeFieldLaw_coincident (mu : ℝ) {u : ℝ} (hu : 0 ≤ u)
    (d : EuclideanSpace ℝ Quad) {C D : Mat2} (hC : C.PosSemidef) (hD : D.PosSemidef)
    (p : Quad) :
    qsiTwoTimeFieldLaw mu u 0 d C D p =
      ((qsiOneTimeJointLaw mu u d C D).map (fun x : EuclideanSpace ℝ Quad => x p)).map
        diagonalObservation := by
  rw [← qsiTwoTimeJointLaw_protocol_marginal mu hu (by norm_num) d hC hD p,
    qsiTwoTimeJointLaw_coincident mu hu d hC hD,
    Measure.map_map (by fun_prop) (by fun_prop),qsi_protocol_repeat_select,
    ← Measure.map_map (by fun_prop) (by fun_prop)]

/-- Exact source squared-distance regression at coincident observations. -/
theorem qsi_two_time_wasserstein_coincident (mu : ℝ) {u : ℝ} (hu : 0 ≤ u)
    (d : EuclideanSpace ℝ Quad) {C D : Mat2} (hC : C.PosSemidef) (hD : D.PosSemidef) :
    wasserstein2Sq (qsiTwoTimeFieldLaw mu u 0 d C D 0) (qsiTwoTimeFieldLaw mu u 0 d C D 1) =
      2*wasserstein2Sq (qsiExactFieldLaw mu u d C D) (qsiSlowFieldLaw mu u d C D) := by
  rw [qsiTwoTimeFieldLaw_coincident mu hu d hC hD 0,
    qsiTwoTimeFieldLaw_coincident mu hu d hC hD 1,
    qsiOneTimeJointLaw_exact_marginal mu hu d hC hD,
    qsiOneTimeJointLaw_slow_marginal mu hu d hC hD,wasserstein2Sq_diagonal]

/-- The source factors sqrt(2*V) and sqrt(V) give D2(u,u)=D1(u),
not an artificial divergence at singular two-time covariance. -/
theorem qsi_normalized_distances_coincident (mu a b c : ℝ) {u V : ℝ}
    (hu : 0 ≤ u) (hV : 0 < V) (d : EuclideanSpace ℝ Quad) {C : Mat2}
    (hC : C.PosSemidef) (hD : (qsiDiffusionMatrix a b c).PosSemidef) :
    qsiTwoTimeDistance mu a b c V u u d C = qsiOneTimeDistance mu a b c V u d C := by
  unfold qsiTwoTimeDistance qsiOneTimeDistance
  rw [sub_self,qsi_two_time_wasserstein_coincident mu hu d hC hD,ENNReal.toReal_mul]
  norm_num only [ENNReal.toReal_ofNat]
  congr 1
  field_simp

end Mukanov

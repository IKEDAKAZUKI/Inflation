import Mukanov.QSI.FiniteProtocols
import Mukanov.QSI.JointLawCovariances

namespace Mukanov
open MeasureTheory Set
open scoped Matrix.Norms.L2Operator

lemma qsiFiniteLagKernel_slow (mu s : ℝ) (i : QSIJointIndex) (a : Quad) :
    qsiFiniteLagKernel mu .slow i s a=qsiOneTimeKernel mu s i.2 a := by
  rcases i with ⟨j,p⟩
  fin_cases p <;> fin_cases a <;>
    simp [qsiFiniteLagKernel,qsiExactLagKernel,qsiReducedLagKernel,qsiProtocolRate,
      qsiProtocolNoiseRow,qsiOneTimeKernel,Mat2.ofEntries] <;> ring

lemma qsiCausalKernel_past (mu u h t : ℝ) (hh : 0 ≤ h) (ht : t ≤ u) :
    causalObservationKernel (qsiFiniteLagKernel mu .slow)
      (fun i : QSIJointIndex => qsiObservationTime u h i.1) t = qsiTwoTimeEarlyKernel mu h (u-t) := by
  have htv : t ≤ u+h := by linarith
  ext i a
  rcases i with ⟨j,p⟩
  fin_cases j <;> simp [causalObservationKernel,qsiObservationTime,qsiTwoTimeEarlyKernel,
    qsiFiniteLagKernel_slow,ht,htv,show u+h-t=(u-t)+h by ring]

lemma qsiCausalKernel_future (mu u h t : ℝ) (ht : u < t) (htv : t ≤ u+h) :
    causalObservationKernel (qsiFiniteLagKernel mu .slow)
      (fun i : QSIJointIndex => qsiObservationTime u h i.1) t = qsiTwoTimeLateKernel mu (u+h-t) := by
  ext i a
  rcases i with ⟨j,p⟩
  fin_cases j <;> simp [causalObservationKernel,qsiObservationTime,qsiTwoTimeLateKernel,
    qsiFiniteLagKernel_slow,not_le.mpr ht,htv]

/-- The finite-family causal integral specializes exactly to the previously
verified two-time shared-history/noise-increment construction. -/
theorem qsiFiniteNoise_slow_twoTime (mu : ℝ) {u h : ℝ} (hu : 0 ≤ u) (hh : 0 ≤ h) (D : Mat2) :
    qsiFiniteNoise mu .slow D (qsiObservationTime u h) (u+h)=qsiTwoTimeNoiseCovariance mu u h D := by
  let K := causalObservationKernel (qsiFiniteLagKernel mu .slow)
    (fun i : QSIJointIndex => qsiObservationTime u h i.1)
  let F := fun t => K t*D*Matrix.transpose (K t)
  let E := fun s => qsiTwoTimeEarlyKernel mu h s*D*Matrix.transpose (qsiTwoTimeEarlyKernel mu h s)
  let L := fun s => qsiTwoTimeLateKernel mu s*D*Matrix.transpose (qsiTwoTimeLateKernel mu s)
  have hint (a b : ℝ) : IntervalIntegrable F volume a b :=
    causalObservation_gram_integrable D _ (qsiFiniteLagKernel_continuous mu .slow) _ a b
  change (∫ t in (0:ℝ)..u+h, F t)=(∫ s in (0:ℝ)..u,E s)+(∫ s in (0:ℝ)..h,L s)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 u) (hint u (u+h))]
  congr 1
  · calc
      (∫ t in (0:ℝ)..u,F t) = ∫ t in (0:ℝ)..u,E (u-t) := by
        apply intervalIntegral.integral_congr
        intro t ht
        have htu : t ≤ u := ht.2.trans (max_le hu le_rfl)
        dsimp [F,K,E]
        rw [qsiCausalKernel_past mu u h t hh htu]
      _ = ∫ s in (0:ℝ)..u,E s := by
        simpa only [sub_self,sub_zero] using intervalIntegral.integral_comp_sub_left E u (a := 0) (b := u)
  · calc
      (∫ t in u..u+h,F t) = ∫ t in u..u+h,L (u+h-t) := by
        apply intervalIntegral.integral_congr_Ioo_of_le (by linarith : u ≤ u+h)
        intro t ht
        dsimp [F,K,L]
        rw [qsiCausalKernel_future mu u h t ht.1 ht.2.le]
      _ = ∫ s in (0:ℝ)..h,L s := by
        simpa only [sub_self,add_sub_cancel_left] using
          intervalIntegral.integral_comp_sub_left L (u+h) (a := u) (b := u+h)

lemma qsiFiniteResponse_slow_twoTime (mu u h : ℝ) :
    qsiFiniteResponse mu .slow (qsiObservationTime u h)=qsiTwoTimeResponse mu u h := by
  ext i a
  simp [qsiFiniteResponse,qsiTwoTimeResponse,qsiOneTimeResponse,qsiProtocolResponse_slow]

lemma qsiFiniteMean_slow_twoTime (mu u h : ℝ) (d : EuclideanSpace ℝ Quad) :
    observationMatrixCLM (qsiTwoTimeResponse mu u h) d=qsiTwoTimeMean mu u h d := by
  ext i
  rcases i with ⟨j,p⟩
  fin_cases p <;> simp [observationMatrixCLM_apply,qsiTwoTimeResponse,qsiOneTimeResponse,
    qsiTwoTimeMean,qsiOneTimeMean,qsiExactFieldMean,qsiSlowFieldMean]

/-- The new finite-J law is a genuine extension of the original source's
one/two-time slow law, not a second model with independently assigned covariance. -/
theorem qsiFiniteFieldLaw_slow_twoTime (mu : ℝ) {u h : ℝ} (hu : 0 ≤ u) (hh : 0 ≤ h)
    (d : EuclideanSpace ℝ Quad) (C D : Mat2) (side : Quad) :
    qsiFiniteFieldLaw mu .slow (qsiObservationTime u h) (u+h) d C D side=
      qsiTwoTimeFieldLaw mu u h d C D side := by
  unfold qsiFiniteFieldLaw finiteObservationLaw qsiTwoTimeFieldLaw
  rw [qsiFiniteNoise_slow_twoTime mu hu hh D,qsiFiniteResponse_slow_twoTime,
    qsiFiniteMean_slow_twoTime]
  unfold comparisonCovariance
  rw [← qsiTwoTimeCovariance_decomposition]
  rfl

end Mukanov

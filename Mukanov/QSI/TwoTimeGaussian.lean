import Mukanov.QSI.OneTimeGaussian
import Mukanov.QSI.GaussianProjections
import Mukanov.QSI.FiniteNoiseGram

namespace Mukanov
open MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

/-- First coordinate labels observation time; second labels exact versus slow. -/
abbrev QSIJointIndex := Quad × Quad

def qsiTimeSelect (q : Quad) (p : Quad) : QSIJointIndex := (q,p)
def qsiProtocolSelect (p : Quad) (q : Quad) : QSIJointIndex := (q,p)

def qsiObservationTime (u h : ℝ) (q : Quad) : ℝ := if q = 0 then u else u+h

noncomputable def qsiTwoTimeResponse (mu u h : ℝ) : Matrix QSIJointIndex Quad ℝ :=
  fun q j => qsiOneTimeResponse mu (qsiObservationTime u h q.1) q.2 j

/-- Both observation times receive the same noise before the first observation.
Using lag s at u, the later observation u+h has lag s+h. -/
noncomputable def qsiTwoTimeEarlyKernel (mu h s : ℝ) : Matrix QSIJointIndex Quad ℝ :=
  fun q j => qsiOneTimeKernel mu (if q.1 = 0 then s else s+h) q.2 j

/-- Noise between the two observations contributes only to the later one. -/
noncomputable def qsiTwoTimeLateKernel (mu s : ℝ) : Matrix QSIJointIndex Quad ℝ :=
  fun q j => if q.1 = 0 then 0 else qsiOneTimeKernel mu s q.2 j

noncomputable def qsiTwoTimeMean (mu u h : ℝ) (d : EuclideanSpace ℝ Quad) :
    EuclideanSpace ℝ QSIJointIndex :=
  WithLp.toLp 2 (fun q => qsiOneTimeMean mu (qsiObservationTime u h q.1) d q.2)

/-- Full four-dimensional joint covariance of the exact and reduced fields at
two times. Independent time increments are added, not independent observations. -/
noncomputable def qsiTwoTimeCovariance (mu u h : ℝ) (C D : Mat2) :
    Matrix QSIJointIndex QSIJointIndex ℝ :=
  finiteJointCovariance (qsiTwoTimeResponse mu u h) C D (qsiTwoTimeEarlyKernel mu h) u +
    finiteNoiseGram D (qsiTwoTimeLateKernel mu) h

noncomputable def qsiTwoTimeJointLaw (mu u h : ℝ) (d : EuclideanSpace ℝ Quad) (C D : Mat2) :
    Measure (EuclideanSpace ℝ QSIJointIndex) :=
  multivariateGaussian (qsiTwoTimeMean mu u h d) (qsiTwoTimeCovariance mu u h C D)

lemma qsiTwoTimeEarlyKernel_continuous (mu h : ℝ) : Continuous (qsiTwoTimeEarlyKernel mu h) := by
  have hc := qsiOneTimeKernel_continuous mu
  unfold qsiTwoTimeEarlyKernel
  apply continuous_pi
  intro q
  apply continuous_pi
  intro j
  by_cases hq : q.1 = 0 <;> simp only [hq, if_true, if_false] <;> fun_prop

lemma qsiTwoTimeLateKernel_continuous (mu : ℝ) : Continuous (qsiTwoTimeLateKernel mu) := by
  have hc := qsiOneTimeKernel_continuous mu
  unfold qsiTwoTimeLateKernel
  apply continuous_pi
  intro q
  apply continuous_pi
  intro j
  by_cases hq : q.1 = 0 <;> simp only [hq, if_true, if_false] <;> fun_prop

theorem qsiTwoTimeCovariance_posSemidef (mu : ℝ) {u h : ℝ} (hu : 0 ≤ u) (hh : 0 ≤ h)
    {C D : Mat2} (hC : C.PosSemidef) (hD : D.PosSemidef) :
    (qsiTwoTimeCovariance mu u h C D).PosSemidef :=
  (finiteJointCovariance_posSemidef _ hC hD _ hu).add (finiteNoiseGram_posSemidef hD _ hh)

lemma qsiTwoTimeResponse_select (mu u h : ℝ) (q : Quad) :
    (qsiTwoTimeResponse mu u h).submatrix (qsiTimeSelect q) id =
      qsiOneTimeResponse mu (qsiObservationTime u h q) := rfl

lemma qsiTwoTimeEarlyKernel_first (mu h s : ℝ) :
    (qsiTwoTimeEarlyKernel mu h s).submatrix (qsiTimeSelect 0) id = qsiOneTimeKernel mu s := by
  ext i j
  simp [qsiTwoTimeEarlyKernel, qsiTimeSelect, Matrix.submatrix_apply]

lemma qsiTwoTimeEarlyKernel_second (mu h s : ℝ) :
    (qsiTwoTimeEarlyKernel mu h s).submatrix (qsiTimeSelect 1) id = qsiOneTimeKernel mu (s+h) := by
  ext i j
  simp [qsiTwoTimeEarlyKernel, qsiTimeSelect, Matrix.submatrix_apply]

lemma qsiTwoTimeLateKernel_first (mu s : ℝ) :
    (qsiTwoTimeLateKernel mu s).submatrix (qsiTimeSelect 0) id = 0 := by
  ext i j
  simp [qsiTwoTimeLateKernel, qsiTimeSelect, Matrix.submatrix_apply]

lemma qsiTwoTimeLateKernel_second (mu s : ℝ) :
    (qsiTwoTimeLateKernel mu s).submatrix (qsiTimeSelect 1) id = qsiOneTimeKernel mu s := by
  ext i j
  simp [qsiTwoTimeLateKernel, qsiTimeSelect, Matrix.submatrix_apply]

/-- The first-time block is exactly the previously constructed actual joint
law covariance. There is no approximation or cross-noise truncation. -/
theorem qsiTwoTimeCovariance_first (mu u h : ℝ) (C D : Mat2) :
    (qsiTwoTimeCovariance mu u h C D).submatrix (qsiTimeSelect 0) (qsiTimeSelect 0) =
      qsiOneTimeCovariance mu u C D := by
  unfold qsiTwoTimeCovariance finiteJointCovariance
  simp only [Matrix.submatrix_add, Pi.add_apply]
  rw [covariance_congruence_submatrix,
    finiteNoiseGram_submatrix D (qsiTwoTimeEarlyKernel_continuous mu h),
    finiteNoiseGram_submatrix D (qsiTwoTimeLateKernel_continuous mu)]
  simp only [qsiTwoTimeResponse_select, qsiTwoTimeEarlyKernel_first,
    qsiTwoTimeLateKernel_first, finiteNoiseGram_zero_kernel, add_zero]
  rfl

/-- Exact consistency of the later-time marginal follows by continuous
integral splitting. The formula includes h=0. -/
theorem qsiTwoTimeCovariance_second (mu u h : ℝ) (C D : Mat2) :
    (qsiTwoTimeCovariance mu u h C D).submatrix (qsiTimeSelect 1) (qsiTimeSelect 1) =
      qsiOneTimeCovariance mu (u+h) C D := by
  unfold qsiTwoTimeCovariance finiteJointCovariance
  simp only [Matrix.submatrix_add, Pi.add_apply]
  rw [covariance_congruence_submatrix,
    finiteNoiseGram_submatrix D (qsiTwoTimeEarlyKernel_continuous mu h),
    finiteNoiseGram_submatrix D (qsiTwoTimeLateKernel_continuous mu)]
  simp only [qsiTwoTimeResponse_select, qsiTwoTimeEarlyKernel_second, qsiTwoTimeLateKernel_second]
  rw [add_assoc, finiteNoiseGram_shift D (qsiOneTimeKernel_continuous mu)]
  simp [qsiObservationTime, qsiOneTimeCovariance, finiteJointCovariance]

lemma qsiTwoTimeCovariance_same_time (mu u h : ℝ) (C D : Mat2) (q : Quad) (i j : Quad) :
    qsiTwoTimeCovariance mu u h C D (q,i) (q,j) =
      qsiOneTimeCovariance mu (qsiObservationTime u h q) C D i j := by
  fin_cases q
  · exact congrArg (fun A : Mat2 => A i j) (qsiTwoTimeCovariance_first mu u h C D)
  · simpa [qsiObservationTime, Matrix.submatrix_apply, qsiTimeSelect] using
      congrArg (fun A : Mat2 => A i j) (qsiTwoTimeCovariance_second mu u h C D)

end Mukanov

namespace Mukanov
open MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

/-- Source one-time common-sample cost, before minimizing over couplings. -/
lemma qsi_one_time_common_cost_bound (mu a b c : ℝ) {n t : ℝ} (ht : 0 ≤ t)
    {d : EuclideanSpace ℝ Quad} {C : Mat2} (hin : QSIInputAdmissible n d C)
    (hD : (qsiDiffusionMatrix a b c).PosSemidef) :
    (qsiExactFieldMean mu t d-qsiSlowFieldMean mu t d)^2 +
      qsiOneTimeCovariance mu t C (qsiDiffusionMatrix a b c) 0 0 +
      qsiOneTimeCovariance mu t C (qsiDiffusionMatrix a b c) 1 1 -
      2*qsiOneTimeCovariance mu t C (qsiDiffusionMatrix a b c) 0 1 ≤
      (2*n+1) * ‖(WithLp.toLp 2 (qsiExactResponseRow mu t-qsiSlowResponseRow mu t) :
        EuclideanSpace ℝ Quad)‖^2 + qsiSynchronousNoiseError mu a b c t := by
  have hcov := qsiOneTimeCovariance_posSemidef mu ht (quantumCovariance_real_posSemidef hin.1) hD
  have hs := (Matrix.isHermitian_iff_isSymm.mp hcov.isHermitian).apply 0 1
  have hv := qsiOneTimeCovariance_difference mu a b c t C
  change qsiOneTimeCovariance mu t C (qsiDiffusionMatrix a b c) 0 0 +
    qsiOneTimeCovariance mu t C (qsiDiffusionMatrix a b c) 1 1 -
    qsiOneTimeCovariance mu t C (qsiDiffusionMatrix a b c) 0 1 -
    qsiOneTimeCovariance mu t C (qsiDiffusionMatrix a b c) 1 0 = _ at hv
  rw [hs] at hv
  have he := row_input_energy_bound hin
    (fun i => qsiExactResponseRow mu t i-qsiSlowResponseRow mu t i)
  rw [← qsi_response_mean_difference_sum] at he
  change _ ≤ (2*n+1) * ‖(WithLp.toLp 2
    (fun i => qsiExactResponseRow mu t i-qsiSlowResponseRow mu t i) : EuclideanSpace ℝ Quad)‖^2 + _
  linarith

/-- A two-time exact or reduced law is a marginal of one and the same
four-dimensional Gaussian, with its complete submatrix covariance. -/
noncomputable def qsiTwoTimeFieldLaw (mu u h : ℝ) (d : EuclideanSpace ℝ Quad)
    (C D : Mat2) (p : Quad) : Measure (EuclideanSpace ℝ Quad) :=
  multivariateGaussian (gaussianSelectCLM (qsiProtocolSelect p) (qsiTwoTimeMean mu u h d))
    ((qsiTwoTimeCovariance mu u h C D).submatrix (qsiProtocolSelect p) (qsiProtocolSelect p))

theorem qsiTwoTimeJointLaw_protocol_marginal (mu : ℝ) {u h : ℝ} (hu : 0 ≤ u) (hh : 0 ≤ h)
    (d : EuclideanSpace ℝ Quad) {C D : Mat2} (hC : C.PosSemidef) (hD : D.PosSemidef)
    (p : Quad) :
    Measure.map (gaussianSelectCLM (qsiProtocolSelect p)) (qsiTwoTimeJointLaw mu u h d C D) =
      qsiTwoTimeFieldLaw mu u h d C D p := by
  exact multivariateGaussian_map_select _ (qsiTwoTimeCovariance_posSemidef mu hu hh hC hD) _

lemma qsiObservationTime_nonneg {u h : ℝ} (hu : 0 ≤ u) (hh : 0 ≤ h) (q : Quad) :
    0 ≤ qsiObservationTime u h q := by
  fin_cases q <;> simp [qsiObservationTime, hu, add_nonneg hu hh]

/-- The actual two-time Gaussian laws satisfy the continuous-time synchronous
certificate, including the coincident-time case. -/
theorem qsi_two_time_transport_upper (mu a b c : ℝ) {n u h : ℝ}
    (hu : 0 ≤ u) (hh : 0 ≤ h)
    {d : EuclideanSpace ℝ Quad} {C : Mat2} (hin : QSIInputAdmissible n d C)
    (hD : (qsiDiffusionMatrix a b c).PosSemidef) :
    (wasserstein2Sq
      (qsiTwoTimeFieldLaw mu u h d C (qsiDiffusionMatrix a b c) 0)
      (qsiTwoTimeFieldLaw mu u h d C (qsiDiffusionMatrix a b c) 1)).toReal ≤
      ((2*n+1) * ‖(WithLp.toLp 2 (qsiExactResponseRow mu u-qsiSlowResponseRow mu u) :
        EuclideanSpace ℝ Quad)‖^2 + qsiSynchronousNoiseError mu a b c u) +
      ((2*n+1) * ‖(WithLp.toLp 2 (qsiExactResponseRow mu (u+h)-qsiSlowResponseRow mu (u+h)) :
        EuclideanSpace ℝ Quad)‖^2 + qsiSynchronousNoiseError mu a b c (u+h)) := by
  have hcov := qsiTwoTimeCovariance_posSemidef mu hu hh (quantumCovariance_real_posSemidef hin.1) hD
  have hw := gaussianSelect_transport_upper (qsiTwoTimeMean mu u h d) hcov
    (qsiProtocolSelect 0) (qsiProtocolSelect 1)
  change (wasserstein2Sq
    (qsiTwoTimeFieldLaw mu u h d C (qsiDiffusionMatrix a b c) 0)
    (qsiTwoTimeFieldLaw mu u h d C (qsiDiffusionMatrix a b c) 1)).toReal ≤ _ at hw
  have hb : (wasserstein2Sq
    (qsiTwoTimeFieldLaw mu u h d C (qsiDiffusionMatrix a b c) 0)
    (qsiTwoTimeFieldLaw mu u h d C (qsiDiffusionMatrix a b c) 1)).toReal ≤
    ∑ q : Quad, ((qsiExactFieldMean mu (qsiObservationTime u h q) d-
      qsiSlowFieldMean mu (qsiObservationTime u h q) d)^2 +
      qsiOneTimeCovariance mu (qsiObservationTime u h q) C (qsiDiffusionMatrix a b c) 0 0 +
      qsiOneTimeCovariance mu (qsiObservationTime u h q) C (qsiDiffusionMatrix a b c) 1 1 -
      2*qsiOneTimeCovariance mu (qsiObservationTime u h q) C (qsiDiffusionMatrix a b c) 0 1) := by
    simpa [qsiProtocolSelect, qsiTwoTimeMean, qsiOneTimeMean, qsiTwoTimeCovariance_same_time] using hw
  have hc := Finset.sum_le_sum (s := Finset.univ) (fun q _ =>
    qsi_one_time_common_cost_bound mu a b c (qsiObservationTime_nonneg hu hh q) hin hD)
  exact hb.trans (by simpa [Fin.sum_univ_two, qsiObservationTime] using hc)

/-- This is the source bivariate normalized upper estimate. It uses the
sum-of-row bound required for the exact endpoint maximum, not a definition of W2. -/
theorem qsi_two_time_normalized_transport_upper (mu a b c : ℝ) {n u h V : ℝ}
    (hu : 0 ≤ u) (hh : 0 ≤ h) (hV : 0 < V)
    {d : EuclideanSpace ℝ Quad} {C : Mat2} (hin : QSIInputAdmissible n d C)
    (hD : (qsiDiffusionMatrix a b c).PosSemidef) :
    (wasserstein2Sq
      (qsiTwoTimeFieldLaw mu u h d C (qsiDiffusionMatrix a b c) 0)
      (qsiTwoTimeFieldLaw mu u h d C (qsiDiffusionMatrix a b c) 1)).toReal / (2*V) ≤
      (qsiActualSlowUpperSq mu n a b c V u + qsiActualSlowUpperSq mu n a b c V (u+h))/2 := by
  have he := div_le_div_of_nonneg_right
    (qsi_two_time_transport_upper mu a b c hu hh hin hD) (show (0:ℝ) ≤ 2*V by positivity)
  unfold qsiActualSlowUpperSq
  rw [← add_div, div_div, mul_comm V 2]
  exact he

end Mukanov

import Mukanov.FiniteTurn.Model

namespace Mukanov

/-- Metric factor used in the smooth global completion. -/
def globalMetricFactor (chi kappa s : ℝ) : ℝ :=
  1 - chi * kappa * s

/-- If the bump-modulated tubular correction has magnitude below 1/2, the
completed metric factor stays uniformly above 1/2. -/
theorem globalMetricFactor_gt_half
    {chi kappa s : ℝ} (hsmall : |chi * kappa * s| < (1 / 2 : ℝ)) :
    (1 / 2 : ℝ) < globalMetricFactor chi kappa s := by
  have hle : chi * kappa * s ≤ |chi * kappa * s| := le_abs_self _
  unfold globalMetricFactor
  linarith

/-- On the inner tube, where the bump is one, the completed metric factor is
exactly the original tubular factor. -/
theorem globalMetricFactor_eq_local
    {chi kappa s : ℝ} (hchi : chi = 1) :
    globalMetricFactor chi kappa s = 1 - kappa * s := by
  simp [globalMetricFactor, hchi]

/-- Completed local metric written in the same two-field coordinates. -/
def completedTubularMetric (chi kappa s : ℝ) : Mat2 :=
  Mat2.ofEntries (globalMetricFactor chi kappa s ^ 2) 0 0 1

theorem completedMetric_eq_local
    {chi kappa s : ℝ} (hchi : chi = 1) :
    completedTubularMetric chi kappa s = tubularMetric kappa s := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [completedTubularMetric, tubularMetric, Mat2.ofEntries,
      globalMetricFactor, hchi]

end Mukanov

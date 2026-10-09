import Mukanov.QSI.HankelBenchmark
import Mukanov.QSI.BoundarySourceCertificate

namespace Mukanov
open MeasureTheory ProbabilityTheory
open scoped ComplexOrder Matrix.Norms.L2Operator

/-- Actual canonical amplitudes of the manuscript at mu=1/5, sigma_c=1/10.
No free amplitude, Wronskian or interval hypothesis is supplied. -/
noncomputable def qsiBenchmarkPhi : ℂ := qsiHankelPhi (qsiHankelOrder (1/5)) (1/10)
noncomputable def qsiBenchmarkMomentum : ℂ := qsiHankelMomentum (qsiHankelOrder (1/5)) (1/10)

/-- The signed Wronskian is an analytic identity of canonical functions,
not a decimal equality or a squared normalization supplied by the caller. -/
theorem qsi_actual_hankel_signed_wronskian :
    (star qsiBenchmarkPhi*qsiBenchmarkMomentum).im=(-1/2:ℝ) :=
  qsiHankel_signed_normalization (by norm_num) qsiHankel_actual_benchmark_intervals.2.2

theorem qsi_actual_hankel_box :
    RationalBound (46579622/100000) (46579623/100000) (Complex.normSq qsiBenchmarkPhi) ∧
    RationalBound (-10956191/1000000) (-10956190/1000000)
      (star qsiBenchmarkPhi*qsiBenchmarkMomentum).re := by
  rw [qsiBenchmarkPhi,qsiBenchmarkMomentum,qsiHankelPhi_normSq,qsiHankel_product_re]
  exact ⟨qsiHankel_actual_benchmark_intervals.1,qsiHankel_actual_benchmark_intervals.2.1⟩

/-- The original diffusion, not an auxiliary rational point or nearby matrix,
inhabits the already verified fixed-time certificate. -/
theorem qsi_actual_hankel_fixed_time :
    QSIReviewFixedTimeBounds (qsiShellQQ qsiBenchmarkPhi)
      (qsiShellQP qsiBenchmarkPhi qsiBenchmarkMomentum) (qsiShellPP qsiBenchmarkMomentum) :=
  qsiSignedShell_fixedTimeBounds qsi_actual_hankel_signed_wronskian
    qsi_actual_hankel_box.1 qsi_actual_hankel_box.2

/-- Direct identification with the boundary-preserving chart follows for
the very same canonical amplitudes. -/
theorem qsi_actual_hankel_diffusion_chart :
    qsiShellDiffusion qsiBenchmarkPhi qsiBenchmarkMomentum =
      qsiBoundaryDiffusion (qsiHankelS (qsiHankelOrder (1/5)) (1/10))
        (qsiHankelQ (qsiHankelOrder (1/5)) (1/10)) := by
  rw [qsiShellDiffusion_eq_boundary qsi_actual_hankel_signed_wronskian,
    qsiBenchmarkPhi,qsiBenchmarkMomentum,qsiHankelPhi_normSq,qsiHankel_product_re]

/-- The original Hankel benchmark gives both source clock orderings with no
numerical premise. T_G remains the Gaussian matrix threshold; its identification
with operator-level all-reference EB is a separate theorem obligation. -/
theorem qsi_actual_hankel_clock_orderings :
    let a := qsiShellQQ qsiBenchmarkPhi
    let b := qsiShellQP qsiBenchmarkPhi qsiBenchmarkMomentum
    let c := qsiShellPP qsiBenchmarkMomentum
    let V := qsiStationaryFieldVariance (1/5) a b c
    ∃ T > 0, qsiEBWitness (1/5) a b c T=0 ∧
      qsiSourceAccuracyTime (1/5) 1 a b c V 15 (1/1000) ≤ ENNReal.ofReal (1/10:ℝ) ∧
      (1/10:ℝ)<T ∧ T<(3/10:ℝ) ∧
      ENNReal.ofReal (3/10:ℝ) ≤ qsiSourceAccuracyTime (1/5) 10 a b c V 15 (1/1000) :=
  qsi_review_fixed_time_orderings qsi_actual_hankel_fixed_time

/-- Microscopic CP for the original canonical Hankel benchmark. -/
theorem qsi_actual_hankel_microscopic_cp :
    (qsiInfinitesimalCP (qsiShellDiffusion qsiBenchmarkPhi qsiBenchmarkMomentum)).PosSemidef := by
  exact qsi_actual_hankel_fixed_time.microscopicCP

/-- The same actual source channel is physically completely positive at
every nonnegative time, not merely at the two certificate times. -/
theorem qsi_actual_hankel_finite_time_cp (N : ℝ) (hN : 0 ≤ N) :
    IsGaussianCP (qsiPatchGaussianData (1/5) N
      (qsiDiffusionMatrix (qsiShellQQ qsiBenchmarkPhi)
        (qsiShellQP qsiBenchmarkPhi qsiBenchmarkMomentum) (qsiShellPP qsiBenchmarkMomentum))
      (qsiDiffusionMatrix_isSymm _ _ _)) :=
  qsiPatchGaussianData_cp _ N _ _ hN qsi_actual_hankel_microscopic_cp

end Mukanov

import Mukanov.QSI.HankelOpenRegions
import Mukanov.QSI.CrossProtocolResolvent

/-! Independent source-facing contracts for the actual canonical Hankel input.
No arbitrary amplitudes, interval assumptions, unproved Wronskians or diffusion
commutation assumptions are provided to these final statements. The canonical
noninteger Hankel chart is explicit and is not an integer-order extension.
-/
namespace Mukanov.PaperSpecV20
open MeasureTheory ProbabilityTheory Set
open scoped ComplexOrder Matrix.Norms.L2Operator

/-- The original formula, with its exact phase and momentum convention. -/
def ActualHankelNormalization : Prop :=
  let nu := qsiHankelOrder (1/5)
  let phase := (((Real.sqrt Real.pi/2 : ℝ) : ℂ)*
    Complex.exp (((Real.pi*(2*nu+1)/4 : ℝ) : ℂ)*Complex.I))
  let phi := phase*qsiHankel1Noninteger nu (1/10)
  let mom := -(phase*((1/10:ℂ)*qsiHankel1Noninteger (nu-1) (1/10)+
    ((3/2-nu:ℝ):ℂ)*qsiHankel1Noninteger nu (1/10)))
  (star phi*mom).im=(-1/2:ℝ)

theorem actualHankelNormalization_checked : ActualHankelNormalization := by
  simpa only [ActualHankelNormalization,qsiBenchmarkPhi,qsiBenchmarkMomentum,
    qsiHankelPhi,qsiHankelMomentum,qsiHankelPhase,Complex.ofReal_div,Complex.ofReal_one,
    Complex.ofReal_ofNat] using qsi_actual_hankel_signed_wronskian

/-- Neither box membership nor the four downstream bounds are hypotheses. -/
def ActualHankelInputIntervals : Prop :=
  RationalBound (46579622/100000) (46579623/100000)
    (Complex.normSq (qsiHankelPhi (qsiHankelOrder (1/5)) (1/10))) ∧
  RationalBound (-10956191/1000000) (-10956190/1000000)
    (star (qsiHankelPhi (qsiHankelOrder (1/5)) (1/10))*
      qsiHankelMomentum (qsiHankelOrder (1/5)) (1/10)).re

theorem actualHankelInputIntervals_checked : ActualHankelInputIntervals := qsi_actual_hankel_box

def ActualHankelFixedTime : Prop :=
  QSIReviewFixedTimeBounds (qsiShellQQ (qsiHankelPhi (qsiHankelOrder (1/5)) (1/10)))
    (qsiShellQP (qsiHankelPhi (qsiHankelOrder (1/5)) (1/10))
      (qsiHankelMomentum (qsiHankelOrder (1/5)) (1/10)))
    (qsiShellPP (qsiHankelMomentum (qsiHankelOrder (1/5)) (1/10)))

theorem actualHankelFixedTime_checked : ActualHankelFixedTime := qsi_actual_hankel_fixed_time

/-- Original canonical amplitudes, physical normalization and both source
ENNReal clocks at the original manuscript benchmark. -/
def ActualBenchmarkOrders : Prop := QSIOriginalHankelClockOrderings ((1/5,1/10):ℝ×ℝ)

theorem actualBenchmarkOrders_checked : ActualBenchmarkOrders :=
  qsiHankel_region_original_clock_orderings qsiHankelOrderingRegion_contains_benchmark

/-- An open set in the manuscript's (mu,sigma_c) plane, not in a substitute
normalized-diffusion chart. No continuity of N_acc is assumed. -/
def ActualPhysicalOpenOrders : Prop :=
  ∃ U : Set (ℝ×ℝ), IsOpen U ∧ ((1/5,1/10):ℝ×ℝ) ∈ U ∧
    U ⊆ QSIHankelPhysicalChart ∧ ∀ p ∈ U, QSIOriginalHankelClockOrderings p

theorem actualPhysicalOpenOrders_checked : ActualPhysicalOpenOrders :=
  qsi_actual_hankel_open_ordering_region

/-- The same actual kernel integral appears on the left. The source scalar
variance, sqrt(mu) factor and B^-1*(exp(N B)-I)*D*c order appear on the right. -/
def ActualCrossResolvent : Prop := ∀ (mu a b c N : ℝ),
  0 < mu → mu < 3/2 → 0 ≤ N → ∀ p : QSIProtocol3,
  let rate := qsiProtocolRate mu p
  let row := qsiProtocolNoiseRow mu p
  let D := qsiDiffusionMatrix a b c
  let B := qsiDrift mu+rate • (1:Mat2)
  qsiProtocolNoiseError mu p D N = mu*qsiNoise mu N D 0 0+
    (∑ i, ∑ j, row i*D i j*row j)*((Real.exp (2*rate*N)-1)/(2*rate))-
    2*(Real.sqrt mu*((B⁻¹*(NormedSpace.exp (N • B)-1)*D).mulVec row) 0)

theorem actualCrossResolvent_checked : ActualCrossResolvent := by
  intro mu a b c N hm hl hN p
  exact qsiProtocolNoiseError_resolvent hm hl p (qsiDiffusionMatrix a b c)
    (qsiDiffusionMatrix_isSymm a b c) N

/-- Resolvent invertibility is derived, not supplied by the specification. -/
def PhysicalResolventInvertible : Prop := ∀ (mu : ℝ), 0 < mu → mu < 3/2 →
  ∀ p : QSIProtocol3, IsUnit (qsiDrift mu+qsiProtocolRate mu p • (1:Mat2))

theorem physicalResolventInvertible_checked : PhysicalResolventInvertible := by
  intro mu hm hl p
  exact qsiProtocolShiftedDrift_invertible hm hl p

end Mukanov.PaperSpecV20

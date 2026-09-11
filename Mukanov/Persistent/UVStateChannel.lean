import Mukanov.Persistent.BeamSplitter
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.CStarAlgebra.Matrix

namespace Mukanov

open Filter MeasureTheory Topology
open scoped Topology Matrix.Norms.L2Operator

structure UVKernelData where
  r : ℝ → ℝ
  rInf : ℝ
  Kosc : ℝ → Mat4
  Krem : ℝ → Mat4
  Gtilde : ℝ → Mat4
  P : ℝ → Mat4
  gK : ℝ → ℝ
  epsOsc : ℝ → ℝ
  epsRem : ℝ → ℝ
  epsTurn : ℝ → ℝ

def UVKernelData.epsUV (d : UVKernelData) (x : ℝ) : ℝ :=
  d.epsOsc x + d.epsRem x + d.epsTurn x

structure UVHypotheses (d : UVKernelData) (xMin cK : ℝ) : Prop where
  xMin_pos : 0 < xMin
  cK_nonneg : 0 ≤ cK
  rInf_ne_zero : d.rInf ≠ 0
  r_tends : Tendsto d.r atTop (𝓝 d.rInf)
  decomposition : ∀ x ≥ xMin,
    d.Gtilde x =
      (d.r x / (2 * x)) • BS4.kBS4 +
      (1 / x) • d.Kosc x + d.Krem x
  epsOsc_nonneg : ∀ x ≥ xMin, 0 ≤ d.epsOsc x
  epsRem_nonneg : ∀ x ≥ xMin, 0 ≤ d.epsRem x
  epsTurn_nonneg : ∀ x ≥ xMin, 0 ≤ d.epsTurn x
  epsOsc_tends : Tendsto d.epsOsc atTop (𝓝 0)
  epsRem_tends : Tendsto d.epsRem atTop (𝓝 0)
  epsTurn_tends : Tendsto d.epsTurn atTop (𝓝 0)
  oscillatoryPrimitiveBound : ∀ x ≥ xMin, ‖d.P x‖ ≤ d.epsOsc x
  remIntegrable : IntegrableOn d.Krem (Set.Ici xMin)
  remTailBound : ∀ x ≥ xMin,
    (∫ u in Set.Ici x, ‖d.Krem u‖) ≤ d.epsRem x
  turnTail : ∀ x ≥ xMin,
    (∫ u in Set.Ici x, |d.r u - d.rInf| / u) ≤ d.epsTurn x
  multiplierEnvelope : ∀ u ≥ xMin,
    ‖d.P u‖ * (‖(1 / u) • d.Kosc u‖ + ‖d.Krem u‖) ≤ d.gK u
  multiplierNonneg : ∀ u ≥ xMin, 0 ≤ d.gK u
  multiplierIntegrable : IntegrableOn d.gK (Set.Ici xMin)
  multiplierTail : ∀ x ≥ xMin,
    (∫ u in Set.Ici x, d.gK u) ≤ cK * (d.epsOsc x + d.epsRem x)

noncomputable def logPreparationPeriod (rInf : ℝ) : ℝ :=
  2 * Real.pi / |rInf|

theorem uvError_tends_zero
    {d : UVKernelData} {xMin cK : ℝ}
    (h : UVHypotheses d xMin cK) :
    Tendsto d.epsUV atTop (𝓝 0) := by
  change Tendsto (fun x => d.epsOsc x + d.epsRem x + d.epsTurn x) atTop (𝓝 0)
  simpa using (h.epsOsc_tends.add h.epsRem_tends).add h.epsTurn_tends

structure PersistentStateChannelData where
  covariance : ℝ → ℝ → Mat4
  limitCovariance : ℝ → Mat4
  responseDet : ℝ → ℝ → ℝ
  noiseDet : ℝ → ℝ → ℝ

structure UVStateChannelConclusion
    (d : UVKernelData) (sc : PersistentStateChannelData) (x : ℝ) : Prop where
  covarianceConverges : Tendsto (fun x0 => sc.covariance x x0) atTop
    (𝓝 (sc.limitCovariance x))
  responseAsymptoticallyPeriodic :
    Tendsto (fun x0 =>
      sc.responseDet x (x0 * Real.exp (logPreparationPeriod d.rInf)) - sc.responseDet x x0)
      atTop (𝓝 0)
  noiseAsymptoticallyPeriodic :
    Tendsto (fun x0 =>
      sc.noiseDet x (x0 * Real.exp (logPreparationPeriod d.rInf)) - sc.noiseDet x x0)
      atTop (𝓝 0)

end Mukanov

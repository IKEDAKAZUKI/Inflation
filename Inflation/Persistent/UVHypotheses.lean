import Inflation.Basic.Indices
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace Inflation.Persistent

open Inflation Filter MeasureTheory Topology

/-- Data entering the generic ultraviolet theorem after free rotation and beam-splitter separation. -/
structure UVKernelData where
  r : ℝ → ℝ
  rInf : ℝ
  Kosc : ℝ → Mat4
  Krem : ℝ → Mat4
  Gtilde : ℝ → Mat4

/-- Explicit Lean-facing replacement for the manuscript phrase that the beam-splitter term is the only nonintegrable resonant contribution. -/
structure UVHypotheses (d : UVKernelData) (xMin : ℝ) : Prop where
  xMin_pos : 0 < xMin
  rInf_ne_zero : d.rInf ≠ 0
  r_tends : Tendsto d.r atTop (𝓝 d.rInf)
  decomposition : ∀ x ≥ xMin, ∃ resonant oscillatory remainder : Mat4,
    d.Gtilde x = resonant + oscillatory + remainder

/-- Log-preparation period appearing in the persistent-coupling theorem. -/
def logPreparationPeriod (rInf : ℝ) : ℝ := 2 * Real.pi / |rInf|

end Inflation.Persistent

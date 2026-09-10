import Mathlib

namespace Mukanov

/-- Paper-level data for the generic ultraviolet theorem.  The structure
matches the revised theorem hierarchy: a limiting covariance is constructed
first, while channel-response periodicity is tracked separately. -/
structure UVStateChannelData where
  preparation : Type
  covariance : preparation → ℝ
  responseDet : preparation → ℝ
  limitCovariance : ℝ
  uvError : preparation → ℝ
  shifted : preparation → preparation

/-- Explicit analytic hypotheses exposed by Theorem 2 after the manuscript
revision.  These are deliberately stronger than prose such as "only the
nonintegrable resonant contribution" and are meant to be discharged by the
Mukhanov--Sasaki modules. -/
structure UVHypotheses (d : UVStateChannelData) : Prop where
  errorNonneg : ∀ p, 0 ≤ d.uvError p
  covarianceBound : ∀ p, |d.covariance p - d.limitCovariance| ≤ d.uvError p
  responsePeriodicity : ∀ p, |d.responseDet (d.shifted p) - d.responseDet p| ≤ d.uvError p

/-- Machine-checkable conclusion bundle corresponding to the generic part of
`thm:uv_state_channel`. -/
structure UVStateChannelConclusion (d : UVStateChannelData) : Prop where
  covarianceControlled : ∀ p, |d.covariance p - d.limitCovariance| ≤ d.uvError p
  responseLogPeriodic : ∀ p, |d.responseDet (d.shifted p) - d.responseDet p| ≤ d.uvError p

/-- Theorem 2's generic bundling step once the decomposition/Volterra/tail
hypotheses have been established. -/
theorem uv_state_channel
    (d : UVStateChannelData)
    (h : UVHypotheses d) :
    UVStateChannelConclusion d :=
  ⟨h.covarianceBound, h.responsePeriodicity⟩

/-- A reusable logical core of Theorem 3: two distinct subsequential limits
of the same response rule are incompatible with a single common limit. -/
theorem distinct_response_limits_exclude_common_limit
    {a b L : ℝ}
    (ha : a = L)
    (hb : b = L)
    (hab : a ≠ b) : False := by
  apply hab
  calc
    a = L := ha
    _ = b := hb.symm

/-- The state/channel separation used by Theorem 3, phrased as an explicit
witness bundle. -/
structure StateChannelNonconvergenceWitness where
  stateLimit : ℝ
  responseLimit₀ : ℝ
  responseLimit₁ : ℝ
  distinctResponse : responseLimit₀ ≠ responseLimit₁

end Mukanov

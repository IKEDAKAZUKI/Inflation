import Mukanov.Gaussian.CompletePositivity

namespace Mukanov

/-- Robertson--Schroedinger uncertainty matrix for a one-mode covariance in
our convention where the vacuum covariance is I/2. -/
noncomputable def covarianceUncertaintyMatrix (sigma : Mat2) : CMat2 :=
  complexify2 sigma + (Complex.I / 2) • complexify2 Mat2.omega

/-- Actual physical covariance condition, rather than a determinant-only
surrogate. -/
def IsQuantumCovariance (sigma : Mat2) : Prop :=
  (covarianceUncertaintyMatrix sigma).PosSemidef

/-- Centered vacuum covariance I/2. -/
def vacuumCovariance : Mat2 := (1 / 2 : ℝ) • (1 : Mat2)

end Mukanov

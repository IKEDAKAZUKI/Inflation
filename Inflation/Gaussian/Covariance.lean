import Inflation.Gaussian.CompletePositivity

namespace Inflation

open scoped ComplexOrder

noncomputable def covarianceUncertaintyMatrix (sigma : Mat2) : CMat2 :=
  complexify2 sigma + (Complex.I / 2) • complexify2 Mat2.omega

def IsQuantumCovariance (sigma : Mat2) : Prop :=
  (covarianceUncertaintyMatrix sigma).PosSemidef

noncomputable def vacuumCovariance : Mat2 := (1 / 2 : ℝ) • (1 : Mat2)

end Inflation

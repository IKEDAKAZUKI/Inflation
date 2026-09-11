import Mukanov.Analysis.MatrixExponential
import Mathlib.LinearAlgebra.Matrix.Notation

namespace Mukanov

abbrev StdMat2 := Matrix (Fin 2) (Fin 2) ℝ

/-- QSI drift matrix in the standard mathlib matrix representation. -/
def qsiDriftMatrix (mu : ℝ) : StdMat2 :=
  !![0, 1; -(mu ^ 2), -3]

/-- Exact QSI response matrix `X(N)=exp(A N)`. -/
noncomputable def qsiXMatrix (mu N : ℝ) : StdMat2 :=
  NormedSpace.exp (N • qsiDriftMatrix mu)

/-- Response part of `eq:qsi_semigroup_matrices`, proved from the matrix
exponential rather than postulated as abstract semigroup data. -/
theorem qsiXMatrix_semigroup (mu N h : ℝ) :
    qsiXMatrix mu (N + h) = qsiXMatrix mu h * qsiXMatrix mu N := by
  unfold qsiXMatrix
  exact matrixExp_sameGenerator_add (qsiDriftMatrix mu) N h

end Mukanov

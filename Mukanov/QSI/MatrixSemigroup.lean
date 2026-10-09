import Mukanov.Analysis.MatrixExponential
import Mukanov.QSI.Drift

namespace Mukanov

def qsiDriftMatrix (mu : ℝ) : Mat2 := qsiDrift mu
noncomputable def qsiXMatrix (mu N : ℝ) : Mat2 :=
  NormedSpace.exp (N • qsiDriftMatrix mu)

theorem qsiXMatrix_semigroup (mu N h : ℝ) :
    qsiXMatrix mu (N + h) = qsiXMatrix mu h * qsiXMatrix mu N := by
  unfold qsiXMatrix
  exact matrixExp_sameGenerator_add (qsiDriftMatrix mu) N h

end Mukanov

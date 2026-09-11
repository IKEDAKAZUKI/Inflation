import Mukanov.QSI.Drift

namespace Mukanov

/-- `2×2` block representation of a two-mode linear propagator. -/
structure TwoModeBlocks where
  A : Mat2
  B : Mat2
  C : Mat2
  D : Mat2

namespace TwoModeBlocks

/-- Block multiplication of two two-mode propagators. -/
def comp (S21 S10 : TwoModeBlocks) : TwoModeBlocks where
  A := Mat2.add (Mat2.mul S21.A S10.A) (Mat2.mul S21.B S10.C)
  B := Mat2.add (Mat2.mul S21.A S10.B) (Mat2.mul S21.B S10.D)
  C := Mat2.add (Mat2.mul S21.C S10.A) (Mat2.mul S21.D S10.C)
  D := Mat2.add (Mat2.mul S21.C S10.B) (Mat2.mul S21.D S10.D)

/-- Equation `eq:response_memory_path`: the curvature-to-entropy-to-curvature
path contributes the second term in the reduced response. -/
theorem response_memory_path (S21 S10 : TwoModeBlocks) :
    (comp S21 S10).A =
      Mat2.add (Mat2.mul S21.A S10.A) (Mat2.mul S21.B S10.C) := rfl

end TwoModeBlocks

end Mukanov

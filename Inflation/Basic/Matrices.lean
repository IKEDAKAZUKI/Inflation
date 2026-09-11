import Inflation.Basic.Indices
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace Inflation

/-- Extract the system-system 2x2 block in the paper's mode-first ordering. -/
def systemBlock (M : Mat4) : Mat2 := fun i j => M (0, i) (0, j)

/-- Extract the system-environment 2x2 block in the paper's mode-first ordering. -/
def environmentBlock (M : Mat4) : Mat2 := fun i j => M (0, i) (1, j)

end Inflation

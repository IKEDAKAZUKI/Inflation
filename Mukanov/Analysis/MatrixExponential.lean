import Mathlib.Analysis.Normed.Algebra.MatrixExponential

namespace Mukanov

/-- Reusable algebraic core of the response semigroup: exponentials of the
same constant matrix generator multiply under addition of evolution time. -/
theorem matrixExp_sameGenerator_add
    {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (N h : ℝ) :
    NormedSpace.exp ((N + h) • A) =
      NormedSpace.exp (h • A) * NormedSpace.exp (N • A) := by
  have hcomm : Commute (h • A) (N • A) :=
    ((Commute.refl A).smul_left h).smul_right N
  rw [add_smul, add_comm (N • A) (h • A)]
  exact Matrix.exp_add_of_commute (h • A) (N • A) hcomm

end Mukanov

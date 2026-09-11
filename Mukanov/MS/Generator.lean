import Mukanov.Symplectic.Blocks

namespace Mukanov

noncomputable def msGenerator (x r m2 : ℝ) : Mat4 :=
  fromBlocks
    (Mat2.ofEntries (-1 / x) (-1) 1 (1 / x))
    (Mat2.ofEntries (r / x) 0 0 0)
    (Mat2.ofEntries 0 0 0 (-r / x))
    (Mat2.ofEntries (-1 / x) (-1) (1 + m2 / x ^ 2) (1 / x))

@[simp] theorem msGenerator_zero_turn_block12 (x m2 : ℝ) :
    block12 (msGenerator x 0 m2) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [msGenerator, Mat2.ofEntries]

@[simp] theorem msGenerator_zero_turn_block21 (x m2 : ℝ) :
    block21 (msGenerator x 0 m2) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [msGenerator, Mat2.ofEntries]

end Mukanov

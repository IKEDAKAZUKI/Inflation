import Inflation.Symplectic.Blocks

namespace Inflation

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

/-- The concrete coupled Mukhanov--Sasaki generator is infinitesimally
symplectic in the paper phase-space ordering. -/
theorem msGenerator_omega_identity (x r m2 : ℝ) :
    msGenerator x r m2 * omega4 +
      omega4 * (msGenerator x r m2).transpose = 0 := by
  ext i j
  rcases i with ⟨im, iq⟩
  rcases j with ⟨jm, jq⟩
  fin_cases im <;> fin_cases iq <;> fin_cases jm <;> fin_cases jq <;>
    simp [msGenerator, fromBlocks, omega4, Mat2.ofEntries, Mat2.omega,
      Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;> ring

end Inflation

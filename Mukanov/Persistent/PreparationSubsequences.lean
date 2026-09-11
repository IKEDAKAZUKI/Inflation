import Mukanov.Persistent.Subsequences

namespace Mukanov

noncomputable def preparationSubsequence
    (x rInf phi : ℝ) (j : ℕ) : ℝ :=
  x * Real.exp ((2 / rInf) *
    (phi + (j : ℝ) * Real.pi * Real.sign rInf))

@[simp] theorem preparationSubsequence_zero
    (x rInf phi : ℝ) :
    preparationSubsequence x rInf phi 0 =
      x * Real.exp ((2 / rInf) * phi) := by
  simp [preparationSubsequence]

end Mukanov

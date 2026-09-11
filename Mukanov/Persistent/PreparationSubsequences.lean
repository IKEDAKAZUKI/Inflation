import Mukanov.Persistent.Subsequences
import Mathlib

namespace Mukanov

open Filter

noncomputable def preparationSubsequence
    (x rInf phi : ℝ) (j : ℕ) : ℝ :=
  x * Real.exp ((2 / rInf) *
    (phi + (j : ℝ) * Real.pi * Real.sign rInf))

/-- Algebraically normalized form of the physical preparation sequence.  The
linearly growing term is written first so its `atTop` limit is syntactically
aligned with the standard `const_mul_atTop` lemma. -/
noncomputable def preparationSubsequenceNormalized
    (x rInf phi : ℝ) (j : ℕ) : ℝ :=
  x * Real.exp ((2 * Real.pi / |rInf|) * (j : ℝ) +
    (2 / rInf) * phi)

@[simp] theorem preparationSubsequence_zero
    (x rInf phi : ℝ) :
    preparationSubsequence x rInf phi 0 =
      x * Real.exp ((2 / rInf) * phi) := by
  simp [preparationSubsequence]

theorem preparationSubsequence_eq_normalized
    {x rInf phi : ℝ} (hr : rInf ≠ 0) (j : ℕ) :
    preparationSubsequence x rInf phi j =
      preparationSubsequenceNormalized x rInf phi j := by
  unfold preparationSubsequence preparationSubsequenceNormalized
  by_cases hp : 0 < rInf
  · rw [Real.sign_of_pos hp, abs_of_pos hp]
    congr 2
    field_simp [ne_of_gt hp]
  · have hn : rInf < 0 := lt_of_le_of_ne (le_of_not_gt hp) hr
    rw [Real.sign_of_neg hn, abs_of_neg hn]
    congr 2
    field_simp [hr]

/-- The explicit preparation subsequences used in Theorem 3 really run to
arbitrarily ultraviolet preparation scales. -/
theorem preparationSubsequence_tendsto_atTop
    {x rInf phi : ℝ} (hx : 0 < x) (hr : rInf ≠ 0) :
    Tendsto (preparationSubsequence x rInf phi) atTop atTop := by
  have habs : 0 < |rInf| := abs_pos.mpr hr
  have hc : 0 < 2 * Real.pi / |rInf| := by positivity
  have hj : Tendsto (fun j : ℕ => (j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hscaled : Tendsto
      (fun j : ℕ => (2 * Real.pi / |rInf|) * (j : ℝ)) atTop atTop :=
    hj.const_mul_atTop hc
  have hlin : Tendsto
      (fun j : ℕ => (2 * Real.pi / |rInf|) * (j : ℝ) + (2 / rInf) * phi)
      atTop atTop :=
    Tendsto.atTop_add hscaled tendsto_const_nhds
  have hexp : Tendsto
      (fun j : ℕ => Real.exp
        ((2 * Real.pi / |rInf|) * (j : ℝ) + (2 / rInf) * phi))
      atTop atTop :=
    Real.tendsto_exp_atTop.comp hlin
  have hmul : Tendsto
      (fun j : ℕ => x * Real.exp
        ((2 * Real.pi / |rInf|) * (j : ℝ) + (2 / rInf) * phi))
      atTop atTop :=
    hexp.const_mul_atTop hx
  have hnorm : Tendsto (preparationSubsequenceNormalized x rInf phi) atTop atTop := by
    simpa [preparationSubsequenceNormalized] using hmul
  exact hnorm.congr' (Filter.Eventually.of_forall fun j =>
    (preparationSubsequence_eq_normalized hr j).symm)

end Mukanov
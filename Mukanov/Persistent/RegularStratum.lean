import Mathlib

namespace Mukanov

/-- Quantitative version of the regular-rank-stratum square-root estimate
used in Theorem 2. -/
theorem sqrt_regular_bound
    {a b δ : ℝ}
    (hδ : 0 < δ)
    (ha : δ ≤ a)
    (hb : δ ≤ b) :
    |Real.sqrt a - Real.sqrt b| ≤
      |a - b| / (2 * Real.sqrt δ) := by
  have ha0 : 0 ≤ a := le_trans hδ.le ha
  have hb0 : 0 ≤ b := le_trans hδ.le hb
  have hsδ : 0 < Real.sqrt δ := Real.sqrt_pos.2 hδ
  have hsA : Real.sqrt δ ≤ Real.sqrt a := Real.sqrt_le_sqrt ha
  have hsB : Real.sqrt δ ≤ Real.sqrt b := Real.sqrt_le_sqrt hb
  have hsum_nonneg : 0 ≤ Real.sqrt a + Real.sqrt b := by positivity
  have hsum : 2 * Real.sqrt δ ≤ Real.sqrt a + Real.sqrt b := by linarith
  have hfactor :
      |Real.sqrt a - Real.sqrt b| * (Real.sqrt a + Real.sqrt b) =
        |a - b| := by
    calc
      |Real.sqrt a - Real.sqrt b| * (Real.sqrt a + Real.sqrt b) =
          |Real.sqrt a - Real.sqrt b| * |Real.sqrt a + Real.sqrt b| := by
            rw [abs_of_nonneg hsum_nonneg]
      _ = |(Real.sqrt a - Real.sqrt b) *
          (Real.sqrt a + Real.sqrt b)| := by
            rw [abs_mul]
      _ = |a - b| := by
            congr 1
            nlinarith [Real.sq_sqrt ha0, Real.sq_sqrt hb0]
  apply (le_div_iff₀ (by positivity : 0 < 2 * Real.sqrt δ)).2
  calc
    |Real.sqrt a - Real.sqrt b| * (2 * Real.sqrt δ) ≤
        |Real.sqrt a - Real.sqrt b| *
          (Real.sqrt a + Real.sqrt b) :=
      mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
    _ = |a - b| := hfactor

end Mukanov

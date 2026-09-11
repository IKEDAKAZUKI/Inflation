import Mukanov.MS.Generator
import Mathlib.Tactic

namespace Mukanov

/-- Free two-oscillator part of the ultraviolet MS generator. -/
def freeMSGenerator : Mat4 :=
  fromBlocks
    (Mat2.ofEntries 0 (-1) 1 0)
    0 0
    (Mat2.ofEntries 0 (-1) 1 0)

/-- Full coefficient of the `1/x` part of the raw generator. -/
def inverseScaleMSGenerator (r : ℝ) : Mat4 :=
  fromBlocks
    (Mat2.ofEntries (-1) 0 0 1)
    (Mat2.ofEntries r 0 0 0)
    (Mat2.ofEntries 0 0 0 (-r))
    (Mat2.ofEntries (-1) 0 0 1)

/-- `1/x^2` entropy-mass contribution. -/
def massMSGenerator (m2 : ℝ) : Mat4 :=
  fromBlocks 0 0 0 (Mat2.ofEntries 0 0 m2 0)

/-- Exact raw decomposition of `eq:ms_generator`.  This is the algebraic
input to the later free-rotation/resonant-average theorem. -/
theorem msGenerator_decomposition
    {x r m2 : ℝ} (hx : x ≠ 0) :
    msGenerator x r m2 =
      freeMSGenerator + (1 / x) • inverseScaleMSGenerator r +
        (1 / x ^ 2) • massMSGenerator m2 := by
  ext i j
  rcases i with ⟨mi, qi⟩
  rcases j with ⟨mj, qj⟩
  fin_cases mi <;> fin_cases qi <;> fin_cases mj <;> fin_cases qj <;>
    simp [msGenerator, freeMSGenerator, inverseScaleMSGenerator,
      massMSGenerator, fromBlocks, Mat2.ofEntries] <;>
    field_simp [hx] <;> ring

end Mukanov

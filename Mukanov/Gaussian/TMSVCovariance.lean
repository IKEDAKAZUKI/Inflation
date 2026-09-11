import Mukanov.Gaussian.Covariance
import Mathlib

namespace Mukanov

/-- `v=n+1/2` in the finite-energy TMSV covariance. -/
noncomputable def tmsvV (n : ℝ) : ℝ := n + 1 / 2

/-- `c=sqrt(n(n+1))` in the finite-energy TMSV covariance. -/
noncomputable def tmsvC (n : ℝ) : ℝ := Real.sqrt (n * (n + 1))

/-- Pauli-Z block appearing in the TMSV covariance. -/
def tmsvZ : Mat2 := Mat2.ofEntries 1 0 0 (-1)

/-- Paper covariance `V_TMSV = [[v I,c Z],[c Z,v I]]` in the same mode-first
phase-space ordering used everywhere else. -/
noncomputable def tmsvCovariance (n : ℝ) : Mat4 :=
  fun i j =>
    if i.1 = j.1 then
      tmsvV n * (1 : Mat2) i.2 j.2
    else
      tmsvC n * tmsvZ i.2 j.2

/-- Exact algebraic identity `c²=v²-1/4` for physical TMSV energy n>=0. -/
theorem tmsvC_sq {n : ℝ} (hn : 0 ≤ n) :
    tmsvC n ^ 2 = tmsvV n ^ 2 - 1 / 4 := by
  have hprod : 0 ≤ n * (n + 1) := mul_nonneg hn (by linarith)
  have hs := Real.sq_sqrt hprod
  unfold tmsvC tmsvV
  nlinarith

/-- Sign used for partial transpose on the reference mode: q_R is unchanged
and p_R changes sign. -/
def referencePTSign (i : Phase) : ℝ :=
  if i.1 = 1 ∧ i.2 = 1 then -1 else 1

/-- Covariance-level partial transpose with respect to the reference mode. -/
def partialTransposeReference (V : Mat4) : Mat4 :=
  fun i j => referencePTSign i * V i j * referencePTSign j

end Mukanov
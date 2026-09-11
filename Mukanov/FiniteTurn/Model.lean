import Mukanov.Symplectic.Omega
import Mathlib

namespace Mukanov

noncomputable def backgroundSpeed (epsilon Mpl : ℝ) : ℝ :=
  Real.sqrt (2 * epsilon) * Mpl

noncomputable def backgroundH (Hstar epsilon N : ℝ) : ℝ :=
  Hstar * Real.exp (-epsilon * N)

noncomputable def finiteTurnProfile
    (r0 Non Noff w N : ℝ) : ℝ :=
  r0 / 2 *
    (Real.tanh ((N - Non) / w) - Real.tanh ((N - Noff) / w))

def trajectoryCurvature (r u : ℝ) : ℝ := r / (2 * u)

def finitePotentialV0 (epsilon Mpl H : ℝ) : ℝ :=
  (3 - epsilon) * Mpl ^ 2 * H ^ 2

def finitePotentialV1 (u H r : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * u * H ^ 2 * r

def finitePotentialV2 (mBare H r : ℝ) : ℝ :=
  mBare ^ 2 + H ^ 2 * r ^ 2 / 4

theorem finitePotentialV2_factorized
    {mBare H r : ℝ} (hH : H ≠ 0) :
    finitePotentialV2 mBare H r =
      H ^ 2 * ((mBare / H) ^ 2 + r ^ 2 / 4) := by
  unfold finitePotentialV2
  field_simp [hH]
  <;> ring

noncomputable def finiteX (epsilon N : ℝ) : ℝ :=
  Real.exp (-(1 - epsilon) * N) / (1 - epsilon)

theorem finiteX_pos {epsilon N : ℝ} (heps : epsilon < 1) :
    0 < finiteX epsilon N := by
  unfold finiteX
  exact div_pos (Real.exp_pos _) (sub_pos.mpr heps)

end Mukanov

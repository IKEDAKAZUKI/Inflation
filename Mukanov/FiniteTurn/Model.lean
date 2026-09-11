import Mukanov.Symplectic.Omega
import Mathlib

namespace Mukanov

/-- Tubular field-space metric on the local two-field model. -/
def tubularMetric (kappa s : ℝ) : Mat2 :=
  Mat2.ofEntries ((1 - kappa * s) ^ 2) 0 0 1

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

def localPotential (V0 V1 V2 s : ℝ) : ℝ :=
  V0 + V1 * s + (1 / 2 : ℝ) * V2 * s ^ 2

theorem finitePotentialV2_factorized
    {mBare H r : ℝ} (hH : H ≠ 0) :
    finitePotentialV2 mBare H r =
      H ^ 2 * ((mBare / H) ^ 2 + r ^ 2 / 4) := by
  unfold finitePotentialV2
  field_simp [hH]
  <;> ring

/-- `c=[(1-epsilon)x]^{-1}` in the finite-turn Hamiltonian. -/
def finiteTurnC (epsilon x : ℝ) : ℝ := 1 / ((1 - epsilon) * x)

def blockMat4 (A B C D : Mat2) : Mat4 := fun i j =>
  if i.1 = 0 then
    if j.1 = 0 then A i.2 j.2 else B i.2 j.2
  else
    if j.1 = 0 then C i.2 j.2 else D i.2 j.2

/-- Dimensionless finite-turn Hamiltonian matrix of `eq:finite_turn_hamiltonian`.
The argument `m2` is `M_s^2/H^2`. -/
def finiteTurnHamiltonian (c r m2 : ℝ) : Mat4 :=
  (-1 : ℝ) • blockMat4
    (Mat2.ofEntries 1 c c 1)
    (Mat2.ofEntries 0 0 (-r * c) 0)
    (Mat2.ofEntries 0 (-r * c) 0 0)
    (Mat2.ofEntries (1 + m2 * c ^ 2) c c 1)

noncomputable def finiteX (epsilon N : ℝ) : ℝ :=
  Real.exp (-(1 - epsilon) * N) / (1 - epsilon)

theorem finiteX_pos {epsilon N : ℝ} (heps : epsilon < 1) :
    0 < finiteX epsilon N := by
  unfold finiteX
  exact div_pos (Real.exp_pos _) (sub_pos.mpr heps)

end Mukanov

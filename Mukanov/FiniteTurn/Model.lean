import Mukanov.MS.Generator
import Mathlib

namespace Mukanov

def tubularMetric (kappa s : ℝ) : Mat2 :=
  Mat2.ofEntries ((1 - kappa * s) ^ 2) 0 0 1

noncomputable def backgroundSpeed (epsilon Mpl : ℝ) : ℝ :=
  Real.sqrt (2 * epsilon) * Mpl
noncomputable def backgroundH (Hstar epsilon N : ℝ) : ℝ :=
  Hstar * Real.exp (-epsilon * N)
noncomputable def finiteTurnProfile (r0 Non Noff w N : ℝ) : ℝ :=
  r0 / 2 * (Real.tanh ((N - Non) / w) - Real.tanh ((N - Noff) / w))
noncomputable def trajectoryCurvature (r u : ℝ) : ℝ := r / (2 * u)
noncomputable def finitePotentialV0 (epsilon Mpl H : ℝ) : ℝ :=
  (3 - epsilon) * Mpl ^ 2 * H ^ 2
noncomputable def finitePotentialV1 (u H r : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * u * H ^ 2 * r
noncomputable def finitePotentialV2 (mBare H r : ℝ) : ℝ :=
  mBare ^ 2 + H ^ 2 * r ^ 2 / 4
noncomputable def localPotential (V0 V1 V2 s : ℝ) : ℝ :=
  V0 + V1 * s + (1 / 2 : ℝ) * V2 * s ^ 2

theorem finitePotentialV2_factorized {mBare H r : ℝ} (hH : H ≠ 0) :
    finitePotentialV2 mBare H r = H ^ 2 * ((mBare / H) ^ 2 + r ^ 2 / 4) := by
  unfold finitePotentialV2
  field_simp [hH]

/-- Turn angular frequency in the manuscript convention `r=2ω_turn/H`. -/
noncomputable def turnAngularFrequency (H r : ℝ) : ℝ := H * r / 2

/-- Covariant entropy mass receives the geometric `3 ω_turn²` contribution. -/
def covariantEntropyMassSq (Vss omegaTurn : ℝ) : ℝ :=
  Vss + 3 * omegaTurn ^ 2

/-- The finite-turn potential curvature plus the covariant turn contribution
reconstructs the mass combination used in the Mukhanov--Sasaki generator. -/
theorem finiteTurn_covariant_entropy_mass
    (mBare H r : ℝ) :
    covariantEntropyMassSq (finitePotentialV2 mBare H r)
      (turnAngularFrequency H r) =
      mBare ^ 2 + H ^ 2 * r ^ 2 := by
  unfold covariantEntropyMassSq finitePotentialV2 turnAngularFrequency
  ring

/-- Dimensionless form `M_s²/H²=(m_bare/H)²+r²`. -/
theorem finiteTurn_covariant_entropy_mass_dimensionless
    {mBare H r : ℝ} (hH : H ≠ 0) :
    covariantEntropyMassSq (finitePotentialV2 mBare H r)
        (turnAngularFrequency H r) / H ^ 2 =
      (mBare / H) ^ 2 + r ^ 2 := by
  rw [finiteTurn_covariant_entropy_mass]
  field_simp [hH] <;> ring

noncomputable def finiteTurnC (epsilon x : ℝ) : ℝ := 1 / ((1 - epsilon) * x)
def blockMat4 (A B C D : Mat2) : Mat4 := fun i j =>
  if i.1 = 0 then if j.1 = 0 then A i.2 j.2 else B i.2 j.2
  else if j.1 = 0 then C i.2 j.2 else D i.2 j.2
noncomputable def finiteTurnHamiltonian (c r m2 : ℝ) : Mat4 :=
  (-1 : ℝ) • blockMat4
    (Mat2.ofEntries 1 c c 1)
    (Mat2.ofEntries 0 0 (-r * c) 0)
    (Mat2.ofEntries 0 (-r * c) 0 0)
    (Mat2.ofEntries (1 + m2 * c ^ 2) c c 1)

/-- First-order generator `Ω₄ H_x` of the finite-turn Hamiltonian. -/
noncomputable def finiteTurnGenerator (c r m2 : ℝ) : Mat4 :=
  omega4 * finiteTurnHamiltonian c r m2

/-- In exact de Sitter, `c=1/x`; a constant-turn finite-turn Hamiltonian
therefore reproduces the persistent-coupling Mukhanov--Sasaki generator. -/
theorem finiteTurnGenerator_deSitter_eq_msGenerator
    {x r m2 : ℝ} (hx : x ≠ 0) :
    finiteTurnGenerator (1 / x) r m2 = msGenerator x r m2 := by
  ext i j
  rcases i with ⟨im, iq⟩
  rcases j with ⟨jm, jq⟩
  fin_cases im <;> fin_cases iq <;> fin_cases jm <;> fin_cases jq <;>
    simp [finiteTurnGenerator, finiteTurnHamiltonian, blockMat4, omega4, Mat2.omega,
      msGenerator, fromBlocks, Mat2.ofEntries, Matrix.mul_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two] <;>
    field_simp [hx] <;> ring
noncomputable def finiteX (epsilon N : ℝ) : ℝ :=
  Real.exp (-(1 - epsilon) * N) / (1 - epsilon)

theorem finiteX_pos {epsilon N : ℝ} (heps : epsilon < 1) :
    0 < finiteX epsilon N := by
  unfold finiteX
  exact div_pos (Real.exp_pos _) (sub_pos.mpr heps)

end Mukanov

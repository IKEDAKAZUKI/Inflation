import Mukanov.Bosonic.HamiltonianGroundState
import Mukanov.Bosonic.HamiltonianGaussianOutput

/-! Exact off-diagonal Hamiltonian regression. The original physical energy
and actual operator entanglement test are used, not a diagonal approximation. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mukanov.Bosonic

def offDiagonalInputHamiltonian : Mat2 := !![2,1;1,2]

lemma off_diagonal_input_hamiltonian_positive : offDiagonalInputHamiltonian.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · apply Matrix.isHermitian_iff_isSymm.mpr
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [offDiagonalInputHamiltonian]
  · intro x hx
    have hn : 0 < (x 0)^2+(x 1)^2 := by
      by_cases h0 : x 0=0
      · have h1 : x 1 ≠ 0 := by
          intro h1
          apply hx
          funext i
          fin_cases i <;> simp [h0,h1]
        simpa [h0] using sq_pos_of_ne_zero h1
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (sq_nonneg _)
    simp [offDiagonalInputHamiltonian,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
    nlinarith [sq_nonneg (x 0+x 1)]

lemma off_diagonal_input_hamiltonian_frequency :
    inputHamiltonianFrequency offDiagonalInputHamiltonian = Real.sqrt 3 := by
  norm_num [inputHamiltonianFrequency,offDiagonalInputHamiltonian,Matrix.det_fin_two]

lemma off_diagonal_input_cross_term : offDiagonalInputHamiltonian 0 1 = 1 := rfl

def identityGaussianInputData : GaussianChannel1 where
  X := 1
  Y := 0
  y_symm := by simp

lemma identity_gaussian_input_physical : identityGaussianInputData.Physical := by
  apply GaussianChannel1.noisePSD_CPScalar_implies_physical identityGaussianInputData
  · exact Matrix.PosSemidef.zero
  · norm_num [OneModeGaussianData.CPScalar,OneModeGaussianData.tau,OneModeGaussianData.y,
      identityGaussianInputData,Mat2.det]

lemma identity_actual_not_eb : ¬ (FockChannel.identity ℕ).IsEntanglementBreaking := by
  intro heb
  have hs := (actual_gaussian_eb_iff_scalar _ identityGaussianInputData actual_gaussian_identity
    identity_gaussian_input_physical).mp heb
  norm_num [OneModeGaussianData.GaussianEBScalar,OneModeGaussianData.tau,OneModeGaussianData.y,
    identityGaussianInputData,Mat2.det] at hs

/-- Unit excitation in a genuine QP-coupled Hamiltonian retains actual output NPT. -/
theorem off_diagonal_unit_budget_actual_npt :
    ∃ (n : ℝ) (hn : 0 < n)
      (he : HasFiniteFockEnergy (hamiltonianPreparedSource offDiagonalInputHamiltonian
        off_diagonal_input_hamiltonian_positive n hn).operator),
      quadraticInputEnergy offDiagonalInputHamiltonian
        (hamiltonianPreparedSource offDiagonalInputHamiltonian off_diagonal_input_hamiltonian_positive n hn) he -
        Real.sqrt 3/2 ≤ 1 ∧
      ¬ 0 ≤ ((hamiltonianInputChannel (FockChannel.identity ℕ) offDiagonalInputHamiltonian
        off_diagonal_input_hamiltonian_positive).sourceTMSVOutputPT n hn).val ∧
      0 < Real.log ‖(hamiltonianInputChannel (FockChannel.identity ℕ) offDiagonalInputHamiltonian
        off_diagonal_input_hamiltonian_positive).sourceTMSVOutputPT n hn‖ := by
  simpa only [off_diagonal_input_hamiltonian_frequency] using
    original_positive_hamiltonian_budget_npt (FockChannel.identity ℕ) identityGaussianInputData
      actual_gaussian_identity identity_gaussian_input_physical offDiagonalInputHamiltonian
      off_diagonal_input_hamiltonian_positive 1 (by norm_num) identity_actual_not_eb

end Mukanov.Bosonic

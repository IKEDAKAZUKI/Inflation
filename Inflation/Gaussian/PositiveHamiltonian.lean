import Inflation.Gaussian.PositiveCanonicalization

/-! Canonical input coordinates for the original arbitrary real symmetric
positive-definite one-mode Hamiltonian. The matrix is constructed from its
positive square root, without assuming a canonicalizing transformation. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Matrix.Norms.L2Operator MatrixOrder
namespace Inflation

/-- The original one-mode symplectic frequency. -/
def inputHamiltonianFrequency (h : Mat2) : ℝ := Real.sqrt (Matrix.det h)

/-- Physical quadratures R=S z for Hamiltonian-normalized input coordinates z. -/
def inputHamiltonianPreparationMatrix (h : Mat2) : Mat2 := (positiveNoiseLeft h)⁻¹

lemma input_hamiltonian_frequency_pos (h : Mat2) (hh : h.PosDef) :
    0 < inputHamiltonianFrequency h := Real.sqrt_pos.mpr hh.det_pos

lemma input_hamiltonian_preparation_det (h : Mat2) (hh : h.PosDef) :
    Matrix.det (inputHamiltonianPreparationMatrix h) = 1 := by
  rw [inputHamiltonianPreparationMatrix, Matrix.det_nonsing_inv,
    positive_noise_left_det h hh.posSemidef hh.det_pos]
  simp

lemma input_hamiltonian_left_symmetric (h : Mat2) :
    (positiveNoiseLeft h).transpose = positiveNoiseLeft h :=
  Matrix.isHermitian_iff_isSymm.mp (positive_noise_left_psd h).isHermitian

lemma input_hamiltonian_preparation_symmetric (h : Mat2) :
    (inputHamiltonianPreparationMatrix h).transpose = inputHamiltonianPreparationMatrix h := by
  change Matrix.transpose ((positiveNoiseLeft h)⁻¹) = (positiveNoiseLeft h)⁻¹
  rw [Matrix.transpose_nonsing_inv]
  change (Mat2.transpose (positiveNoiseLeft h))⁻¹ = _
  rw [input_hamiltonian_left_symmetric]

lemma input_hamiltonian_left_preparation (h : Mat2) (hh : h.PosDef) :
    positiveNoiseLeft h * inputHamiltonianPreparationMatrix h = 1 := by
  exact Matrix.mul_nonsing_inv _ (by rw [positive_noise_left_det h hh.posSemidef hh.det_pos]; exact isUnit_one)

lemma input_hamiltonian_preparation_left (h : Mat2) (hh : h.PosDef) :
    inputHamiltonianPreparationMatrix h * positiveNoiseLeft h = 1 := by
  exact Matrix.nonsing_inv_mul _ (by rw [positive_noise_left_det h hh.posSemidef hh.det_pos]; exact isUnit_one)

/-- The actual Hamiltonian becomes omega/2 times the sum of the canonical
squared quadratures. Off-diagonal Hamiltonians are retained. -/
theorem input_hamiltonian_canonical_congruence (h : Mat2) (hh : h.PosDef) :
    (inputHamiltonianPreparationMatrix h).transpose * h * inputHamiltonianPreparationMatrix h =
      inputHamiltonianFrequency h • (1 : Mat2) := by
  have hr := positive_noise_reconstruction h hh.posSemidef hh.det_pos
  rw [input_hamiltonian_left_symmetric] at hr
  rw [input_hamiltonian_preparation_symmetric]
  calc
    _ = inputHamiltonianPreparationMatrix h *
        (positiveNoiseLeft h * (Real.sqrt (Matrix.det h) • (1 : Mat2)) * positiveNoiseLeft h) *
        inputHamiltonianPreparationMatrix h := congrArg
          (fun A : Mat2 => inputHamiltonianPreparationMatrix h * A * inputHamiltonianPreparationMatrix h) hr.symm
    _ = inputHamiltonianFrequency h • (1 : Mat2) := by
      rw [← mul_assoc, ← mul_assoc, input_hamiltonian_preparation_left h hh, one_mul,
        mul_assoc, input_hamiltonian_left_preparation h hh, mul_one]
      rfl


/-- Independent symplectic normalization follows from the determinant in one mode. -/
theorem input_hamiltonian_preparation_symplectic (h : Mat2) (hh : h.PosDef) :
    inputHamiltonianPreparationMatrix h * Mat2.omega *
      (inputHamiltonianPreparationMatrix h).transpose = Mat2.omega := by
  have hs := Mat2.mul_omega_mul_transpose (inputHamiltonianPreparationMatrix h)
  simpa only [Mat2.mul,Mat2.transpose,Mat2.smul,Mat2.det,
    input_hamiltonian_preparation_det h hh,one_smul] using hs

end Inflation

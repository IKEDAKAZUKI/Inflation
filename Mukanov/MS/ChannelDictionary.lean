import Mukanov.Gaussian.Covariance
import Mukanov.Symplectic.Blocks
import Mathlib

namespace Mukanov

open scoped ComplexOrder

/-- The system response block of the reduced curvature channel. -/
def msChannelResponse (A : Mat2) : Mat2 := A

/-- Entropy-induced added noise `Y=B sigma_E B^T`. -/
def msChannelNoise (B sigmaE : Mat2) : Mat2 :=
  B * sigmaE * B.transpose

/-- Final system covariance for an initially factorized system-environment
Gaussian state. -/
def msOutputCovariance (A B sigmaS sigmaE : Mat2) : Mat2 :=
  A * sigmaS * A.transpose + msChannelNoise B sigmaE

theorem ms_covariance_decomposition (A B sigmaS sigmaE : Mat2) :
    msOutputCovariance A B sigmaS sigmaE =
      A * sigmaS * A.transpose + B * sigmaE * B.transpose := by
  rfl

def msInitialCrossContribution (A B Cse : Mat2) : Mat2 :=
  A * Cse * B.transpose + B * Cse.transpose * A.transpose

@[simp] theorem msInitialCrossContribution_zero (A B : Mat2) :
    msInitialCrossContribution A B 0 = 0 := by
  ext i j
  simp [msInitialCrossContribution, Mat2.transpose, Matrix.mul_apply,
    Matrix.transpose_apply, Fin.sum_univ_two]

/-- Two-mode covariance assembled from system covariance `sigmaS`, retained
environment covariance `sigmaE`, and system-environment cross covariance
`Cse`. -/
def msJointCovariance (sigmaS Cse sigmaE : Mat2) : Mat4 :=
  fromBlocks sigmaS Cse Cse.transpose sigmaE

/-- Exact block-multiplication identity for a correlated reference trajectory.
The cross terms are absent from a replacement channel only because the new
system input is prepared in product with the retained environment. -/
theorem ms_correlated_system_covariance
    (A B C D sigmaS Cse sigmaE : Mat2) :
    block11
      (fromBlocks A B C D * msJointCovariance sigmaS Cse sigmaE *
        (fromBlocks A B C D).transpose) =
      A * sigmaS * A.transpose + B * sigmaE * B.transpose +
        msInitialCrossContribution A B Cse := by
  rw [block11_mul, block11_mul, block12_mul]
  simp [msJointCovariance, msInitialCrossContribution, Matrix.add_mul,
    Matrix.mul_add, mul_assoc]
  module

/-- Product replacement protocol: setting the initial cross covariance to zero
recovers the reduced Gaussian channel covariance with no hidden reference
trajectory term. -/
theorem ms_product_replacement_system_covariance
    (A B C D sigmaS sigmaE : Mat2) :
    block11
      (fromBlocks A B C D * msJointCovariance sigmaS 0 sigmaE *
        (fromBlocks A B C D).transpose) =
      msOutputCovariance A B sigmaS sigmaE := by
  rw [ms_correlated_system_covariance]
  rw [msInitialCrossContribution_zero]
  simp [msOutputCovariance, msChannelNoise]

/-- Top-left block of symplecticity. -/
def TopLeftSymplecticIdentity (A B : Mat2) : Prop :=
  A * Mat2.omega * A.transpose + B * Mat2.omega * B.transpose = Mat2.omega

/-- The system-system block of full paper-order symplecticity. -/
theorem paperSymplectic_topLeft
    {S : Mat4} (hS : IsPaperSymplectic S) :
    TopLeftSymplecticIdentity (systemBlock S) (environmentBlock S) := by
  change S * omega4 * S.transpose = omega4 at hS
  unfold TopLeftSymplecticIdentity
  ext i j
  have h := congrArg (fun M : Mat4 => M (0, i) (0, j)) hS
  fin_cases i <;> fin_cases j <;>
    simpa [systemBlock, environmentBlock, omega4, Matrix.mul_apply,
      Matrix.transpose_apply, Fintype.sum_prod_type, Fin.sum_univ_two] using h

theorem response_defect_eq_environment
    {A B : Mat2} (h : TopLeftSymplecticIdentity A B) :
    Mat2.omega - A * Mat2.omega * A.transpose =
      B * Mat2.omega * B.transpose := by
  unfold TopLeftSymplecticIdentity at h
  calc
    Mat2.omega - A * Mat2.omega * A.transpose
        = (A * Mat2.omega * A.transpose + B * Mat2.omega * B.transpose) -
            A * Mat2.omega * A.transpose := by rw [h]
    _ = B * Mat2.omega * B.transpose := by abel

/-- Determinant version of the top-left symplectic identity. -/
theorem symplectic_block_det_sum_one
    {A B : Mat2} (h : TopLeftSymplecticIdentity A B) :
    Matrix.det A + Matrix.det B = 1 := by
  unfold TopLeftSymplecticIdentity at h
  have hA : A * Mat2.omega * A.transpose = Matrix.det A • Mat2.omega := by
    simpa [Mat2.mul, Mat2.transpose, Mat2.det, Mat2.smul] using
      Mat2.mul_omega_mul_transpose A
  have hB : B * Mat2.omega * B.transpose = Matrix.det B • Mat2.omega := by
    simpa [Mat2.mul, Mat2.transpose, Mat2.det, Mat2.smul] using
      Mat2.mul_omega_mul_transpose B
  rw [hA, hB] at h
  have he := congrArg (fun M : Mat2 => M 0 1) h
  simpa [Mat2.omega] using he

/-- A single environment mode fixes the determinant of the transferred
noise exactly. -/
theorem msChannelNoise_det (B sigmaE : Mat2) :
    Matrix.det (msChannelNoise B sigmaE) =
      (Matrix.det B) ^ 2 * Matrix.det sigmaE := by
  unfold msChannelNoise
  rw [Matrix.det_mul, Matrix.det_mul]
  have hBT : Matrix.det B.transpose = Matrix.det B := Matrix.det_transpose B
  rw [hBT]
  ring

/-- Paper identity `det B = 1-det A`. -/
theorem dilation_response_identity
    {A B : Mat2} (h : TopLeftSymplecticIdentity A B) :
    Matrix.det B = 1 - Matrix.det A := by
  linarith [symplectic_block_det_sum_one h]

/-- Determinant identity with the environment block eliminated by full
symplecticity. -/
theorem msChannelNoise_det_from_symplectic
    {A B sigmaE : Mat2} (h : TopLeftSymplecticIdentity A B) :
    Matrix.det (msChannelNoise B sigmaE) =
      (1 - Matrix.det A) ^ 2 * Matrix.det sigmaE := by
  rw [msChannelNoise_det, dilation_response_identity h]

noncomputable def environmentSymplecticEigenvalue (sigmaE : Mat2) : ℝ :=
  Real.sqrt (Matrix.det sigmaE)

/-- For one environment mode, the invariant added-noise scalar is exactly
`ν_E |1-τ|`.  No regular-rank lower bound on `det Y` is needed. -/
theorem msChannelNoise_y_identity
    {A B sigmaE : Mat2}
    (hAB : TopLeftSymplecticIdentity A B) :
    Real.sqrt (Matrix.det (msChannelNoise B sigmaE)) =
      environmentSymplecticEigenvalue sigmaE * |1 - Matrix.det A| := by
  rw [msChannelNoise_det_from_symplectic hAB]
  rw [Real.sqrt_mul (sq_nonneg (1 - Matrix.det A))]
  rw [Real.sqrt_sq_eq_abs]
  simp [environmentSymplecticEigenvalue, mul_comm]

noncomputable def msGaussianCPMatrix (A B sigmaE : Mat2) : CMat2 :=
  complexify2 (msChannelNoise B sigmaE) +
    (Complex.I / 2) • complexify2
      (Mat2.omega - A * Mat2.omega * A.transpose)

/-- Manuscript equation `eq:ms_channel_cp_factorization`, before applying PSD. -/
theorem ms_gaussian_cp_factorization
    {A B sigmaE : Mat2} (h : TopLeftSymplecticIdentity A B) :
    msGaussianCPMatrix A B sigmaE =
      complexify2 B * covarianceUncertaintyMatrix sigmaE *
        (complexify2 B).conjTranspose := by
  unfold msGaussianCPMatrix covarianceUncertaintyMatrix msChannelNoise
  rw [response_defect_eq_environment h]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [complexify2, Mat2.omega, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply] <;>
    ring

/-- The MS reduced covariance map satisfies the complex Gaussian CP matrix
condition as a direct consequence of symplecticity and the entropy uncertainty
relation. -/
theorem ms_gaussian_cp_matrix_posSemidef
    {A B sigmaE : Mat2}
    (hAB : TopLeftSymplecticIdentity A B)
    (hE : IsQuantumCovariance sigmaE) :
    (msGaussianCPMatrix A B sigmaE).PosSemidef := by
  rw [ms_gaussian_cp_factorization hAB]
  exact hE.mul_mul_conjTranspose_same (complexify2 B)

/-- Same CP result, now discharged from the full 4x4 symplectic propagator. -/
theorem ms_gaussian_cp_of_paperSymplectic
    {S : Mat4} {sigmaE : Mat2}
    (hS : IsPaperSymplectic S)
    (hE : IsQuantumCovariance sigmaE) :
    (msGaussianCPMatrix (systemBlock S) (environmentBlock S) sigmaE).PosSemidef :=
  ms_gaussian_cp_matrix_posSemidef (paperSymplectic_topLeft hS) hE

theorem msChannelNoise_isSymm
    (B sigmaE : Mat2) (hE : sigmaE.IsSymm) :
    (msChannelNoise B sigmaE).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  have hs := hE.apply
  simp [msChannelNoise, Mat2.transpose, Matrix.mul_apply,
    Matrix.transpose_apply, Fin.sum_univ_two]
  rw [hs 0 1, hs 1 0]
  ring

def msOneModeGaussianData
    (A B sigmaE : Mat2) (hE : sigmaE.IsSymm) : OneModeGaussianData where
  X := A
  Y := msChannelNoise B sigmaE
  y_symm := msChannelNoise_isSymm B sigmaE hE

@[simp] theorem msOneModeGaussianData_X
    (A B sigmaE : Mat2) (hE) :
    (msOneModeGaussianData A B sigmaE hE).X = A := rfl

@[simp] theorem msOneModeGaussianData_Y
    (A B sigmaE : Mat2) (hE) :
    (msOneModeGaussianData A B sigmaE hE).Y = B * sigmaE * B.transpose := rfl

end Mukanov

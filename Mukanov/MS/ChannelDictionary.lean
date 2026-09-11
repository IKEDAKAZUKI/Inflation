import Mukanov.Gaussian.CompletePositivity
import Mathlib

namespace Mukanov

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

/-- Top-left block of symplecticity. -/
def TopLeftSymplecticIdentity (A B : Mat2) : Prop :=
  A * Mat2.omega * A.transpose + B * Mat2.omega * B.transpose = Mat2.omega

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

/-- Determinant version of the same top-left symplectic block identity:
`det A + det B = 1`. -/
theorem symplectic_block_det_sum_one
    {A B : Mat2} (h : TopLeftSymplecticIdentity A B) :
    Matrix.det A + Matrix.det B = 1 := by
  have hA : A * Mat2.omega * A.transpose = Matrix.det A • Mat2.omega := by
    simpa [Mat2.mul, Mat2.transpose, Mat2.det, Mat2.smul] using
      Mat2.mul_omega_mul_transpose A
  have hB : B * Mat2.omega * B.transpose = Matrix.det B • Mat2.omega := by
    simpa [Mat2.mul, Mat2.transpose, Mat2.det, Mat2.smul] using
      Mat2.mul_omega_mul_transpose B
  rw [hA, hB] at h
  have he := congrArg (fun M : Mat2 => M 0 1) h
  simpa [Mat2.omega, add_smul] using he

/-- Paper identity `det B = 1-det A`. -/
theorem dilation_response_identity
    {A B : Mat2} (h : TopLeftSymplecticIdentity A B) :
    Matrix.det B = 1 - Matrix.det A := by
  linarith [symplectic_block_det_sum_one h]

def msOneModeGaussianData
    (A B sigmaE : Mat2)
    (hdet : 0 ≤ Matrix.det (msChannelNoise B sigmaE)) : OneModeGaussianData where
  X := A
  Y := msChannelNoise B sigmaE
  noiseDetNonneg := hdet

@[simp] theorem msOneModeGaussianData_X
    (A B sigmaE : Mat2) (hdet) :
    (msOneModeGaussianData A B sigmaE hdet).X = A := rfl

@[simp] theorem msOneModeGaussianData_Y
    (A B sigmaE : Mat2) (hdet) :
    (msOneModeGaussianData A B sigmaE hdet).Y = B * sigmaE * B.transpose := rfl

end Mukanov

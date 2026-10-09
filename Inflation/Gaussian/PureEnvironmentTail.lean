import Inflation.Symplectic.InverseBounds
import Inflation.MukhanovSasaki.ChannelDictionary

namespace Inflation
open scoped Matrix.Norms.L2Operator ComplexOrder

lemma real_conjTranspose_matrix {m n : Type*} (A : Matrix m n ℝ) :
    A.conjTranspose = A.transpose := by ext i j; simp

lemma real_opNorm_transpose {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) : ‖A.transpose‖ = ‖A‖ := by
  rw [← real_conjTranspose_matrix A]
  exact Matrix.l2_opNorm_conjTranspose A

lemma omega2_opNorm : ‖Mat2.omega‖ = 1 := by
  have hs : Mat2.omega * Mat2.omega = -(1 : Mat2) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [Mat2.omega, Matrix.mul_apply, Fin.sum_univ_two]
  have ht : Mat2.omega.conjTranspose = -Mat2.omega := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Mat2.omega]
  have h := Matrix.l2_opNorm_conjTranspose_mul_self Mat2.omega
  rw [ht, neg_mul, hs, neg_neg, norm_one] at h
  nlinarith [norm_nonneg Mat2.omega]

/-- In dimension two, the symplectic identity gives the sharp determinant
norm bound without a singular-value or square-root construction. -/
theorem abs_det_le_opNorm_sq (C : Mat2) : |Matrix.det C| ≤ ‖C‖ ^ 2 := by
  have hid : C * Mat2.omega * C.transpose = Matrix.det C • Mat2.omega :=
    Mat2.mul_omega_mul_transpose C
  have hn : ‖Matrix.det C • Mat2.omega‖ = |Matrix.det C| := by
    rw [norm_smul, Real.norm_eq_abs, omega2_opNorm, mul_one]
  rw [← hn, ← hid]
  calc
    _ ≤ ‖C * Mat2.omega‖ * ‖C.transpose‖ := norm_mul_le _ _
    _ ≤ (‖C‖ * ‖Mat2.omega‖) * ‖C.transpose‖ :=
      mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ = ‖C‖ ^ 2 := by simp only [omega2_opNorm, Mat2.transpose, real_opNorm_transpose]; ring

/-- Coordinate restriction onto one physical mode. -/
def selectMode (mode : Mode) : Matrix Quad Phase ℝ :=
  fun i j => if j.1 = mode ∧ i = j.2 then 1 else 0

lemma selectMode_mul_transpose (mode : Mode) :
    selectMode mode * (selectMode mode).transpose = (1 : Mat2) := by
  ext i j
  fin_cases mode <;> fin_cases i <;> fin_cases j <;>
    norm_num [selectMode, Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

lemma selectMode_opNorm (mode : Mode) : ‖selectMode mode‖ = 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (selectMode mode).transpose
  rw [real_conjTranspose_matrix, Matrix.transpose_transpose, selectMode_mul_transpose,
    norm_one, real_opNorm_transpose] at h
  nlinarith [norm_nonneg (selectMode mode)]

lemma block12_eq_compression (A : Mat4) :
    block12 A = selectMode 0 * A * (selectMode 1).transpose := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [block12, selectMode, Matrix.mul_apply, Matrix.transpose_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two]

theorem block12_opNorm_le (A : Mat4) : ‖block12 A‖ ≤ ‖A‖ := by
  rw [block12_eq_compression]
  calc
    _ ≤ ‖selectMode 0 * A‖ * ‖(selectMode 1).transpose‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖selectMode 0‖ * ‖A‖) * ‖(selectMode 1).transpose‖ :=
      mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ = ‖A‖ := by rw [real_opNorm_transpose, selectMode_opNorm, selectMode_opNorm]; ring

/-- Algebraic purity identity, with the actual correlated joint covariance. -/
theorem pure_joint_environment_det_identity (VS C VE : Mat2) (hE : VE.IsSymm)
    (hp : msJointCovariance VS C VE * omega4 * msJointCovariance VS C VE =
      (1 / 4 : ℝ) • omega4) :
    Matrix.det VE + Matrix.det C = (1 / 4 : ℝ) := by
  have h := congrArg (fun M : Mat4 => M (1, 0) (1, 1)) hp
  have hs := hE.apply 0 1
  simp [msJointCovariance, fromBlocks, omega4, Mat2.omega, Mat2.transpose,
    Matrix.transpose_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] at h
  simp [Matrix.det_fin_two, hs] at h ⊢
  nlinarith [h]

/-- One-mode quantum uncertainty implies the environmental vacuum lower bound. -/
theorem environment_eigenvalue_ge_half (VE : Mat2) (hE : VE.IsSymm)
    (hQ : IsQuantumCovariance VE) : (1 / 2 : ℝ) ≤ environmentSymplecticEigenvalue VE := by
  let Phi : GaussianChannel1 := ⟨⟨0, VE, hE⟩⟩
  have hp : Phi.Physical := by
    simpa [GaussianChannel1.Physical, IsGaussianCP, gaussianCPMatrix, Phi,
      Mat2.mul, Mat2.transpose, IsQuantumCovariance, covarianceUncertaintyMatrix] using hQ
  have hh := GaussianChannel1.physical_implies_CPScalar Phi hp
  simpa [OneModeGaussianData.CPScalar, OneModeGaussianData.tau, OneModeGaussianData.y,
    Mat2.det, Phi, environmentSymplecticEigenvalue] using hh

/-- Exact purity plus quantum uncertainty forces the environmental excess
above vacuum to be quadratic in the cross-covariance block. -/
theorem pure_environment_quadratic_cross_bound (VS C VE : Mat2)
    (hE : VE.IsSymm) (hQ : IsQuantumCovariance VE)
    (hp : msJointCovariance VS C VE * omega4 * msJointCovariance VS C VE =
      (1 / 4 : ℝ) • omega4) :
    0 ≤ environmentSymplecticEigenvalue VE - 1 / 2 ∧
      environmentSymplecticEigenvalue VE - 1 / 2 ≤ ‖C‖ ^ 2 := by
  have hnu := environment_eigenvalue_ge_half VE hE hQ
  have hedet := pure_joint_environment_det_identity VS C VE hE hp
  have hpos : 0 < Real.sqrt (Matrix.det VE) := by
    change (1 / 2 : ℝ) ≤ Real.sqrt (Matrix.det VE) at hnu
    linarith
  have hd : 0 ≤ Matrix.det VE := (Real.sqrt_pos.mp hpos).le
  have hs : environmentSymplecticEigenvalue VE ^ 2 = Matrix.det VE := Real.sq_sqrt hd
  have hmid : environmentSymplecticEigenvalue VE - 1 / 2 ≤ |Matrix.det C| := by
    have ha := le_abs_self (-Matrix.det C)
    rw [abs_neg] at ha
    nlinarith [sq_nonneg (environmentSymplecticEigenvalue VE - 1 / 2)]
  exact ⟨by linarith, hmid.trans (abs_det_le_opNorm_sq C)⟩

/-- The norm of the deviation from full vacuum controls the cross block. -/
theorem pure_environment_quadratic_tail_bound (VS C VE : Mat2)
    (hE : VE.IsSymm) (hQ : IsQuantumCovariance VE)
    (hp : msJointCovariance VS C VE * omega4 * msJointCovariance VS C VE =
      (1 / 4 : ℝ) • omega4) :
    0 ≤ environmentSymplecticEigenvalue VE - 1 / 2 ∧
      environmentSymplecticEigenvalue VE - 1 / 2 ≤
        ‖msJointCovariance VS C VE - (1 / 2 : ℝ) • (1 : Mat4)‖ ^ 2 := by
  have hh := pure_environment_quadratic_cross_bound VS C VE hE hQ hp
  have hc : block12 (msJointCovariance VS C VE - (1 / 2 : ℝ) • (1 : Mat4)) = C := by
    ext i j
    simp [block12, msJointCovariance, fromBlocks, Matrix.one_apply]
  have hb := block12_opNorm_le (msJointCovariance VS C VE - (1 / 2 : ℝ) • (1 : Mat4))
  rw [hc] at hb
  refine ⟨hh.1, hh.2.trans ?_⟩
  nlinarith [norm_nonneg C, norm_nonneg (msJointCovariance VS C VE - (1 / 2 : ℝ) • (1 : Mat4))]

/-- Explicit inverse-square consequence. Applying it to BD still requires
construction of a pure BD covariance and its inverse-linear norm estimate. -/
theorem pure_environment_inverse_square_rate (VS C VE : Mat2)
    (hE : VE.IsSymm) (hQ : IsQuantumCovariance VE)
    (hp : msJointCovariance VS C VE * omega4 * msJointCovariance VS C VE =
      (1 / 4 : ℝ) • omega4) {K x : ℝ} (hK : 0 ≤ K) (hx : 0 < x)
    (ht : ‖msJointCovariance VS C VE - (1 / 2 : ℝ) • (1 : Mat4)‖ ≤ K / x) :
    0 ≤ environmentSymplecticEigenvalue VE - 1 / 2 ∧
      environmentSymplecticEigenvalue VE - 1 / 2 ≤ K ^ 2 / x ^ 2 := by
  have h := pure_environment_quadratic_tail_bound VS C VE hE hQ hp
  refine ⟨h.1, h.2.trans ?_⟩
  rw [← div_pow]
  have hk := div_nonneg hK hx.le
  nlinarith [norm_nonneg (msJointCovariance VS C VE - (1 / 2 : ℝ) • (1 : Mat4))]

/-- Two vacuum-excess bounds control a change of environmental marginal. -/
theorem environment_pair_difference_bound {nu1 nu2 d1 d2 : ℝ}
    (h1 : 0 ≤ nu1 - 1 / 2 ∧ nu1 - 1 / 2 ≤ d1 ^ 2)
    (h2 : 0 ≤ nu2 - 1 / 2 ∧ nu2 - 1 / 2 ≤ d2 ^ 2) :
    |nu2 - nu1| ≤ d1 ^ 2 + d2 ^ 2 := by
  apply abs_le.mpr
  constructor <;> nlinarith [sq_nonneg d1, sq_nonneg d2]

end Inflation

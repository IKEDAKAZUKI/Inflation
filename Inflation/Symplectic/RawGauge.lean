import Inflation.Gaussian.ConstructedCovariance

namespace Inflation
open Filter Topology Set
open scoped Matrix.Norms.L2Operator ComplexOrder

/-- Orthogonality is used only for vacuum and norm preservation. -/
theorem orthogonal4_inverse {U : Mat4} (hU : U.transpose * U = 1) : U⁻¹ = U.transpose :=
  Matrix.inv_eq_left_inv hU

theorem orthogonal4_opNorm {U : Mat4} (hU : U.transpose * U = 1) : ‖U‖ = 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self U
  rw [real_conjTranspose4, hU, norm_one] at h
  nlinarith [norm_nonneg U]

theorem orthogonal4_inverse_opNorm {U : Mat4} (hU : U.transpose * U = 1) : ‖U⁻¹‖ = 1 := by
  rw [orthogonal4_inverse hU, opNorm_transpose4, orthogonal4_opNorm hU]

/-- Restore a moving frame without assuming a flow or covariance as data. -/
noncomputable def restoredFundamental (U F : ℝ → Mat4) (x : ℝ) : Mat4 := U x * F x

noncomputable def restoredFlow (U F : ℝ → Mat4) (x y : ℝ) : Mat4 :=
  restoredFundamental U F x * (F y)⁻¹ * (U y)⁻¹

theorem restoredFlow_eq_fundamentalFlow (U F : ℝ → Mat4) (x y : ℝ) :
    restoredFlow U F x y = fundamentalFlow (restoredFundamental U F) x y := by
  simp only [restoredFlow, fundamentalFlow, restoredFundamental, Matrix.mul_inv_rev, mul_assoc]

/-- The noncommutative gauge identity cancels the dressed generator. -/
theorem restoredFundamental_hasDerivAt {U F G K : ℝ → Mat4} {x : ℝ}
    (hU : HasDerivAt U (G x * U x - U x * K x) x)
    (hF : HasDerivAt F (K x * F x) x) :
    HasDerivAt (restoredFundamental U F) (G x * restoredFundamental U F x) x := by
  have h := hU.mul hF
  have he : (G x * U x - U x * K x) * F x + U x * (K x * F x) =
      G x * (U x * F x) := by noncomm_ring
  change HasDerivAt (U * F) (G x * (U x * F x)) x
  rw [he] at h
  exact h

theorem restoredFundamental_symplectic {U F : ℝ → Mat4} {x : ℝ}
    (hU : IsPaperSymplectic (U x)) (hF : IsPaperSymplectic (F x)) :
    IsPaperSymplectic (restoredFundamental U F x) := paperSymplectic_mul hU hF

/-- Equality with any actual initial-value solution of the raw equation.
The derivative of the frame must have been proved for the chosen frame. -/
theorem restoredFlow_eq_of_raw_ode {U F G K S : ℝ → Mat4} {a y : ℝ}
    (hU : ∀ x ∈ Ioi a, HasDerivAt U (G x * U x - U x * K x) x)
    (hF : ∀ x ∈ Ioi a, HasDerivAt F (K x * F x) x)
    (hsU : ∀ x ∈ Ioi a, IsPaperSymplectic (U x))
    (hsF : ∀ x ∈ Ioi a, IsPaperSymplectic (F x))
    (hG : ∀ x ∈ Ioi a, (G x).transpose * omega4 + omega4 * G x = 0)
    (hS : ∀ x ∈ Ioi a, HasDerivAt S (G x * S x) x)
    (hy : a < y) (hi : S y = 1) :
    ∀ x ∈ Ioi a, S x = restoredFlow U F x y := by
  intro x hx
  rw [restoredFlow_eq_fundamentalFlow]
  exact fundamentalFlow_eq_of_ode
    (fun z hz => restoredFundamental_hasDerivAt (hU z hz) (hF z hz))
    (fun z hz => restoredFundamental_symplectic (hsU z hz) (hsF z hz)) hG hS hy hi x hx

/-- The initialization error is rotated, not assumed to retain its entries. -/
noncomputable def restoredInitializationError (U Sigma : Mat4) : Mat4 :=
  U⁻¹ * (Sigma - (1/2:ℝ) • (1:Mat4)) * (U⁻¹).transpose

theorem restoredInitializationError_norm {U : Mat4} (Sigma : Mat4)
    (hU : U.transpose * U = 1) :
    ‖restoredInitializationError U Sigma‖ ≤ ‖Sigma - (1/2:ℝ) • (1:Mat4)‖ := by
  have h := covariance_congruence_norm U⁻¹ (Sigma - (1/2:ℝ) • (1:Mat4))
  simpa only [restoredInitializationError, orthogonal4_inverse_opNorm hU, one_pow, one_mul] using h

theorem restoredInitializationError_identity {U : Mat4} (Sigma : Mat4)
    (hU : U.transpose * U = 1) :
    (1/2:ℝ) • (1:Mat4) + restoredInitializationError U Sigma = U⁻¹ * Sigma * (U⁻¹).transpose := by
  unfold restoredInitializationError
  rw [Matrix.mul_sub, Matrix.sub_mul]
  have he : U⁻¹ * ((1/2:ℝ) • (1:Mat4)) * (U⁻¹).transpose = (1/2:ℝ) • (1:Mat4) := by
    rw [orthogonal4_inverse hU, Matrix.transpose_transpose]
    simp only [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU]
  rw [he]; abel

/-- Exact raw covariance expression with the same U, F and initialization. -/
theorem restoredFlow_covariance_identity (U F : ℝ → Mat4) (x y : ℝ) (Sigma : Mat4)
    (hU : (U y).transpose * U y = 1) :
    restoredFlow U F x y * Sigma * (restoredFlow U F x y).transpose =
      restoredFundamental U F x * (F y)⁻¹ *
        ((1/2:ℝ) • (1:Mat4) + restoredInitializationError (U y) Sigma) *
        ((F y)⁻¹).transpose * (restoredFundamental U F x).transpose := by
  rw [restoredInitializationError_identity Sigma hU]
  simp only [restoredFlow, Matrix.transpose_mul, mul_assoc]

/-- Raw-frame state estimate obtained by substitution in the existing bound.
Symplecticity is required for F, orthogonality for initialization rotation. -/
theorem restoredFlow_covariance_linear_bound (U F : ℝ → Mat4) (x y : ℝ) (Sigma : Mat4)
    (hU : (U y).transpose * U y = 1) (hF : IsPaperSymplectic (F y))
    (hsmall : ‖F y - 1‖ ≤ 1) {eps : ℝ}
    (hIn : ‖Sigma - (1/2:ℝ) • (1:Mat4)‖ ≤ eps) :
    ‖restoredFlow U F x y * Sigma * (restoredFlow U F x y).transpose -
      symplecticVacuumCovariance (restoredFundamental U F x)‖ ≤
    ‖restoredFundamental U F x‖^2 * ((3/2:ℝ) * ‖F y - 1‖ + 4*eps) := by
  rw [restoredFlow_covariance_identity U F x y Sigma hU]
  exact symplectic_covariance_linear_error_bound (restoredFundamental U F x) (F y)
    (restoredInitializationError (U y) Sigma) hF hsmall
    ((restoredInitializationError_norm Sigma hU).trans hIn)

/-- The restored limit has the actual two-mode uncertainty condition.
Orthogonality alone would not justify this assertion. -/
theorem restoredLimit_uncertainty {U F : ℝ → Mat4} {x : ℝ}
    (hU : IsPaperSymplectic (U x)) (hF : IsPaperSymplectic (F x)) :
    (covariance4Uncertainty (symplecticVacuumCovariance (restoredFundamental U F x))).PosSemidef :=
  symplecticVacuum_uncertainty (restoredFundamental_symplectic hU hF)

end Inflation

import Inflation.Symplectic.FundamentalEvolution
import Inflation.Analysis.CovariancePerturbation
import Inflation.Gaussian.CompletePositivity

namespace Inflation
open Filter Topology Set
open scoped Matrix.Norms.L2Operator ComplexOrder

abbrev CMat4 := Matrix Phase Phase ℂ

def complexify4 (A : Mat4) : CMat4 := fun i j => (A i j : ℂ)

@[simp] theorem complexify4_one : complexify4 (1 : Mat4) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [complexify4, Matrix.one_apply, h]

@[simp] theorem complexify4_mul (A B : Mat4) :
    complexify4 (A * B) = complexify4 A * complexify4 B := by
  ext i j
  simp [complexify4, Matrix.mul_apply]

@[simp] theorem complexify4_conjTranspose (A : Mat4) :
    (complexify4 A).conjTranspose = complexify4 A.transpose := by
  ext i j; simp [complexify4]

@[simp] theorem complexify4_smul (a : ℝ) (A : Mat4) :
    complexify4 (a • A) = (a : ℂ) • complexify4 A := by
  ext i j; simp [complexify4]

noncomputable def covariance4Uncertainty (V : Mat4) : CMat4 :=
  complexify4 V + (Complex.I / 2) • complexify4 omega4

/-- The limit candidate is constructed, rather than supplied as a field. -/
noncomputable def symplecticVacuumCovariance (S : Mat4) : Mat4 :=
  (1 / 2 : ℝ) • (S * S.transpose)

theorem symplecticVacuumCovariance_psd (S : Mat4) :
    (symplecticVacuumCovariance S).PosSemidef := by
  have h := Matrix.posSemidef_self_mul_conjTranspose S
  rw [real_conjTranspose4] at h
  exact h.smul (by norm_num : (0 : ℝ) ≤ 1 / 2)

/-- Vacuum uncertainty is a positive orthogonal projection over ℂ. -/
theorem vacuum4_uncertainty_psd :
    (covariance4Uncertainty ((1 / 2 : ℝ) • (1 : Mat4))).PosSemidef := by
  let P := covariance4Uncertainty ((1 / 2 : ℝ) • (1 : Mat4))
  have he : P * P.conjTranspose = P := by
    ext i j
    rcases i with ⟨im, iq⟩; rcases j with ⟨jm, jq⟩
    fin_cases im <;> fin_cases iq <;> fin_cases jm <;> fin_cases jq <;>
      norm_num [P, covariance4Uncertainty, complexify4, omega4, Mat2.omega,
        Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two, Complex.I_sq] <;> ring_nf <;> norm_num [Complex.I_sq]
  have h := Matrix.posSemidef_self_mul_conjTranspose P
  rwa [he] at h

theorem symplecticVacuum_uncertainty_factorization {S : Mat4}
    (hS : IsPaperSymplectic S) :
    covariance4Uncertainty (symplecticVacuumCovariance S) =
      complexify4 S * covariance4Uncertainty ((1 / 2 : ℝ) • (1 : Mat4)) *
        (complexify4 S).conjTranspose := by
  unfold covariance4Uncertainty symplecticVacuumCovariance
  rw [Matrix.mul_add, Matrix.add_mul, complexify4_conjTranspose]
  simp only [complexify4_smul, complexify4_one, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, complexify4_mul]
  rw [← complexify4_mul S omega4, ← complexify4_mul (S * omega4) S.transpose, hS]

theorem symplecticVacuum_uncertainty {S : Mat4} (hS : IsPaperSymplectic S) :
    (covariance4Uncertainty (symplecticVacuumCovariance S)).PosSemidef := by
  rw [symplecticVacuum_uncertainty_factorization hS]
  exact vacuum4_uncertainty_psd.mul_mul_conjTranspose_same (complexify4 S)

/-- Exact purity follows from the two symplectic identities. -/
theorem symplecticVacuum_purity {S : Mat4} (hS : IsPaperSymplectic S) :
    symplecticVacuumCovariance S * omega4 * symplecticVacuumCovariance S =
      (1 / 4 : ℝ) • omega4 := by
  unfold symplecticVacuumCovariance
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have he : S * S.transpose * omega4 * (S * S.transpose) = omega4 := by
    calc
      _ = S * (S.transpose * omega4 * S) * S.transpose := by noncomm_ring
      _ = omega4 := by rw [paperSymplectic_transpose_form hS, hS]
  rw [he]; norm_num

/-- Exact surface consistency for the covariance transported by the
constructed flow. Identifying it as BD requires a positive-frequency theorem. -/
theorem fundamentalFlow_covariance_consistency (F : ℝ → Mat4) (x y : ℝ)
    (hy : IsPaperSymplectic (F y)) :
    fundamentalFlow F x y * symplecticVacuumCovariance (F y) *
      (fundamentalFlow F x y).transpose = symplecticVacuumCovariance (F x) := by
  unfold fundamentalFlow symplecticVacuumCovariance
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.transpose_mul]
  congr 1
  have ht : (F y).transpose * ((F y)⁻¹).transpose = 1 := by
    simpa using congrArg Matrix.transpose (paperSymplectic_inv_mul hy)
  calc
    _ = F x * ((F y)⁻¹ * F y) *
        ((F y).transpose * ((F y)⁻¹).transpose) * (F x).transpose := by noncomm_ring
    _ = F x * (F x).transpose := by rw [paperSymplectic_inv_mul hy, ht]; simp

/-- The algebraic candidate and the exact covariance error use the same W. -/
theorem constructed_covariance_error (W F E : Mat4) (hF : IsPaperSymplectic F) :
    ‖W * F⁻¹ * ((1 / 2 : ℝ) • (1 : Mat4) + E) * (F⁻¹).transpose * W.transpose -
      symplecticVacuumCovariance W‖ ≤
    ‖W‖ ^ 2 * (‖F - 1‖ + ‖F - 1‖ ^ 2 / 2 + (1 + ‖F - 1‖) ^ 2 * ‖E‖) :=
  symplectic_covariance_perturbation_bound W F E hF

end Inflation

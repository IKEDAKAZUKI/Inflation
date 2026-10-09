import Inflation.Symplectic.RawGauge
import Inflation.Symplectic.InverseBounds
import Inflation.Ultraviolet.Kernels

namespace Inflation
open Filter Topology Set
open scoped Matrix.Norms.L2Operator

theorem bsRotation4_scalar_form (t : ℝ) :
    bsRotation4 t = Real.cos t • (1:Mat4) + Real.sin t • BS4.kBS4 := by
  ext i j
  rcases i with ⟨im,iq⟩; rcases j with ⟨jm,jq⟩
  fin_cases im <;> fin_cases iq <;> fin_cases jm <;> fin_cases jq <;>
    simp [bsRotation4, BS4.toMat4, BS4.rotation, BS4.modeMatrix, BS4.kBS4, BS4.kBS]

theorem kBS4_mul_self : BS4.kBS4 * BS4.kBS4 = -(1:Mat4) := by
  ext i j
  rcases i with ⟨im,iq⟩; rcases j with ⟨jm,jq⟩
  fin_cases im <;> fin_cases iq <;> fin_cases jm <;> fin_cases jq <;>
    norm_num [BS4.toMat4, BS4.modeMatrix, BS4.kBS4, BS4.kBS,
      Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

theorem kBS4_commutes_omega : BS4.kBS4 * omega4 = omega4 * BS4.kBS4 := by
  ext i j
  rcases i with ⟨im,iq⟩; rcases j with ⟨jm,jq⟩
  fin_cases im <;> fin_cases iq <;> fin_cases jm <;> fin_cases jq <;>
    norm_num [BS4.toMat4, BS4.modeMatrix, BS4.kBS4, BS4.kBS, omega4, Mat2.omega,
      Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

@[simp] theorem bsRotation4_transpose (t : ℝ) : (bsRotation4 t).transpose = bsRotation4 (-t) := by
  unfold bsRotation4
  rw [← BS4.toMat4_transpose, BS4.rotation_transpose]

@[simp] theorem bsRotation4_mul_neg (t : ℝ) : bsRotation4 t * bsRotation4 (-t) = 1 := by
  unfold bsRotation4
  rw [← BS4.toMat4_mul, ← BS4.rotation_add]
  simp

@[simp] theorem bsRotation4_inv (t : ℝ) : (bsRotation4 t)⁻¹ = bsRotation4 (-t) := by
  exact Matrix.inv_eq_right_inv (bsRotation4_mul_neg t)

theorem bsRotation4_symplectic (t : ℝ) : IsPaperSymplectic (bsRotation4 t) := by
  have hc : bsRotation4 t * omega4 = omega4 * bsRotation4 t := by
    rw [bsRotation4_scalar_form]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      one_mul, mul_one, kBS4_commutes_omega]
  change bsRotation4 t * omega4 * (bsRotation4 t).transpose = omega4
  rw [hc, mul_assoc, bsRotation4_transpose, bsRotation4_mul_neg, mul_one]

theorem bsRotation4_hasDerivAt (t : ℝ) :
    HasDerivAt bsRotation4 (BS4.kBS4 * bsRotation4 t) t := by
  have h := ((Real.hasDerivAt_cos t).smul_const (1:Mat4)).add
    ((Real.hasDerivAt_sin t).smul_const BS4.kBS4)
  have hf : (fun u => Real.cos u • (1:Mat4) + Real.sin u • BS4.kBS4) = bsRotation4 :=
    funext (fun u => (bsRotation4_scalar_form u).symm)
  have hd : (-Real.sin t) • (1:Mat4) + Real.cos t • BS4.kBS4 = BS4.kBS4 * bsRotation4 t := by
    rw [bsRotation4_scalar_form]
    simp only [Matrix.mul_add, Matrix.mul_smul, mul_one, kBS4_mul_self]
    module
  change HasDerivAt (fun u : ℝ => Real.cos u • (1:Mat4) + Real.sin u • BS4.kBS4)
    ((-Real.sin t) • (1:Mat4) + Real.cos t • BS4.kBS4) t at h
  rw [hf, hd] at h
  exact h

/-- The manuscript free generator is -omega4: this is a local rotation,
not a beam-splitter rotation between the two physical modes. -/
noncomputable def freeRotation4 (t : ℝ) : Mat4 :=
  Real.cos t • (1:Mat4) - Real.sin t • omega4

theorem freeRotation4_transpose (t : ℝ) :
    (freeRotation4 t).transpose = Real.cos t • (1:Mat4) + Real.sin t • omega4 := by
  simp [freeRotation4, Matrix.transpose_sub, omega4_transpose]

theorem freeRotation4_orthogonal (t : ℝ) : (freeRotation4 t).transpose * freeRotation4 t = 1 := by
  rw [freeRotation4_transpose]
  unfold freeRotation4
  calc
    _ = (Real.cos t ^ 2 + Real.sin t ^ 2) • (1:Mat4) := by
      simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        one_mul, mul_one, omega4_mul_self]
      module
    _ = 1 := by rw [Real.cos_sq_add_sin_sq]; simp

theorem freeRotation4_symplectic (t : ℝ) : IsPaperSymplectic (freeRotation4 t) := by
  have hc : freeRotation4 t * omega4 = omega4 * freeRotation4 t := by
    simp only [freeRotation4, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
      Matrix.mul_smul, one_mul, mul_one]
  change freeRotation4 t * omega4 * (freeRotation4 t).transpose = omega4
  rw [hc, mul_assoc, mul_eq_one_comm.mp (freeRotation4_orthogonal t), mul_one]

theorem freeRotation4_hasDerivAt (t : ℝ) :
    HasDerivAt freeRotation4 (-omega4 * freeRotation4 t) t := by
  have h := ((Real.hasDerivAt_cos t).smul_const (1:Mat4)).sub
    ((Real.hasDerivAt_sin t).smul_const omega4)
  have hd : (-Real.sin t) • (1:Mat4) - Real.cos t • omega4 = -omega4 * freeRotation4 t := by
    simp only [freeRotation4, Matrix.mul_sub, Matrix.mul_smul, mul_one, neg_mul, omega4_mul_self]
    module
  rw [hd] at h
  exact h

@[simp] theorem bsRotation4_opNorm (t : ℝ) : ‖bsRotation4 t‖ = 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (bsRotation4 t)
  rw [real_conjTranspose4, bsRotation4, BS4.rotation4_orthogonal, norm_one] at h
  change 1 = ‖bsRotation4 t‖ * ‖bsRotation4 t‖ at h
  nlinarith [norm_nonneg (bsRotation4 t)]

noncomputable def freeRotation2 (t : ℝ) : Mat2 :=
  Real.cos t • (1:Mat2) - Real.sin t • Mat2.omega

lemma freeRotation2_det (t : ℝ) : Matrix.det (freeRotation2 t) = 1 := by
  simp [freeRotation2, Matrix.det_fin_two, Mat2.omega]
  nlinarith [Real.sin_sq_add_cos_sq t]

lemma systemBlock_mul_freeRotation (S : Mat4) (t : ℝ) :
    systemBlock (S*freeRotation4 t) = systemBlock S*freeRotation2 t := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [systemBlock, freeRotation4, freeRotation2, omega4, Mat2.omega,
      Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;> ring

/-- Only the local free preparation rotation is removed. This does not assert
invariance of the full noise matrix for an anisotropic environment. -/
theorem systemDet_mul_freeRotation (S : Mat4) (t : ℝ) :
    Matrix.det (systemBlock (S*freeRotation4 t)) = Matrix.det (systemBlock S) := by
  rw [systemBlock_mul_freeRotation, Matrix.det_mul, freeRotation2_det, mul_one]

lemma kBS4_opNorm : ‖BS4.kBS4‖ = 1 := by
  apply orthogonal4_opNorm
  have ht : BS4.kBS4.transpose = -BS4.kBS4 := by
    ext i j
    rcases i with ⟨im,iq⟩; rcases j with ⟨jm,jq⟩
    fin_cases im <;> fin_cases iq <;> fin_cases jm <;> fin_cases jq <;>
      norm_num [BS4.kBS4, BS4.toMat4, BS4.kBS, BS4.modeMatrix]
  rw [ht, neg_mul, kBS4_mul_self, neg_neg]

/-- Unit Lipschitz constant in the actual Euclidean operator norm. -/
theorem bsRotation4_lipschitz (alpha beta : ℝ) :
    ‖bsRotation4 alpha-bsRotation4 beta‖ ≤ |alpha-beta| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := (univ : Set ℝ)) (f := bsRotation4)
    (f' := fun t => BS4.kBS4*bsRotation4 t) (C := 1)
    (fun t _ => (bsRotation4_hasDerivAt t).hasDerivWithinAt)
    (fun t _ => (norm_mul_le _ _).trans_eq (by rw [kBS4_opNorm, bsRotation4_opNorm, one_mul]))
    (convex_univ : Convex ℝ (univ : Set ℝ)) (mem_univ beta) (mem_univ alpha)
  simpa only [one_mul, Real.norm_eq_abs] using h

lemma bsRotation4_add_pi (t : ℝ) : bsRotation4 (t+Real.pi) = -bsRotation4 t := by
  rw [bsRotation4_scalar_form, bsRotation4_scalar_form]
  simp only [Real.cos_add_pi, Real.sin_add_pi, neg_smul]
  abel

lemma bsRotation4_sub_pi (t : ℝ) : bsRotation4 (t-Real.pi) = -bsRotation4 t := by
  rw [bsRotation4_scalar_form, bsRotation4_scalar_form]
  simp only [Real.cos_sub_pi, Real.sin_sub_pi, neg_smul]
  abel


end Inflation

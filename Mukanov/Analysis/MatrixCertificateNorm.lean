import Mukanov.Analysis.PreconditionedResidual
import Mukanov.Analysis.CertificatePolynomial

/-! Finite entrywise certificates dominate the existing spectral norm.
No alternate norm instance is used in the ODE estimates. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mukanov
open scoped Matrix.Norms.L2Operator
open WithLp

theorem euclidean_norm_le_entry_sum (v : EuclideanSpace ℝ Phase) :
    ‖v‖ ≤ ∑ i,|v i| := by
  have h : v=∑ i : Phase,PiLp.single 2 i (v i) := by
    ext j
    simp [PiLp.single_apply]
  calc
    ‖v‖ = ‖∑ i : Phase,PiLp.single 2 i (v i)‖ := congrArg norm h
    _ ≤ ∑ i : Phase,‖(PiLp.single 2 i (v i):EuclideanSpace ℝ Phase)‖ := norm_sum_le _ _
    _ = _ := by simp [PiLp.norm_single,Real.norm_eq_abs]

theorem matrix_spectral_le_entry_sum (M : Mat4) :
    ‖M‖ ≤ ∑ i,∑ j,|M i j| := by
  change ‖Matrix.toEuclideanCLM (n := Phase) (𝕜 := ℝ) M‖ ≤ _
  apply ContinuousLinearMap.opNorm_le_bound (Matrix.toEuclideanCLM (n := Phase) (𝕜 := ℝ) M) (by positivity)
  intro v
  apply (euclidean_norm_le_entry_sum (Matrix.toEuclideanCLM (n := Phase) (𝕜 := ℝ) M v)).trans
  change (∑ i,|∑ j,M i j*v j|) ≤ _
  calc
    _ ≤ ∑ i,∑ j,|M i j*v j| := Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i,∑ j,|M i j| * ‖v‖ := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v j) (abs_nonneg _)
    _ = _ := by simp only [Finset.sum_mul]

theorem matrix_entry_le_spectral (M : Mat4) (i j : Phase) : |M i j| ≤ ‖M‖ := by
  let v : EuclideanSpace ℝ Phase := PiLp.single 2 j 1
  have h := (PiLp.norm_apply_le (Matrix.toEuclideanCLM (n := Phase) (𝕜 := ℝ) M v) i).trans
    ((Matrix.toEuclideanCLM (n := Phase) (𝕜 := ℝ) M).le_opNorm v)
  simpa [v,PiLp.single_apply,Matrix.ofLp_toEuclideanCLM,Matrix.mulVec, dotProduct,
    PiLp.ofLp_single,Pi.single_apply,PiLp.norm_single,← Matrix.l2_opNorm_toEuclideanCLM] using h

theorem matrix_entry_error_bound (F P : Mat4) {epsilon : ℝ}
    (h : ‖F-P‖ ≤ epsilon) (i j : Phase) : |F i j-P i j| ≤ epsilon :=
  (matrix_entry_le_spectral (F-P) i j).trans h

/-- One finite rational coefficient list per matrix entry. -/
abbrev CertificateMatrixPolynomial := Phase → Phase → List ℚ

def certificateMatrixEval (P : CertificateMatrixPolynomial) (x : ℝ) : Mat4 :=
  fun i j => certificatePolynomial (P i j) x

def certificateMatrixBound (P : CertificateMatrixPolynomial) : ℚ :=
  ∑ i,∑ j,certificatePolyBound (P i j)

theorem certificate_matrix_spectral_bound (P : CertificateMatrixPolynomial) {x : ℝ}
    (hx : |x| ≤ 1) : ‖certificateMatrixEval P x‖ ≤ (certificateMatrixBound P:ℝ) := by
  apply (matrix_spectral_le_entry_sum _).trans
  calc
    _ ≤ ∑ i,∑ j,(certificatePolyBound (P i j):ℝ) :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => certificate_polynomial_bound _ hx))
    _ = _ := by simp [certificateMatrixBound]

end Mukanov

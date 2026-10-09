import Mukanov.QSI.CoherentProbe

namespace Mukanov
open scoped ComplexOrder Matrix.Norms.L2Operator

/-- The source uncertainty condition implies a real positive covariance. -/
theorem quantumCovariance_real_posSemidef {C : Mat2} (hC : IsQuantumCovariance C) :
    C.PosSemidef := by
  have hU : (covarianceUncertaintyMatrix C).PosSemidef := hC
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · rw [Matrix.IsHermitian.ext_iff]
    intro i j
    have h := congrArg Complex.re (hU.isHermitian.apply i j)
    fin_cases i <;> fin_cases j <;>
      simpa [covarianceUncertaintyMatrix, complexify2, Mat2.omega, Mat2.ofEntries] using h
  · intro x
    have h := hU.dotProduct_mulVec_nonneg (fun i => (x i : ℂ))
    have hr := (Complex.nonneg_iff.mp h).1
    simpa [covarianceUncertaintyMatrix, complexify2, Mat2.omega, Mat2.ofEntries,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hr

/-- Quadratic variance in a real input direction. -/
noncomputable def rowCovariance (r : Quad → ℝ) (C : Mat2) : ℝ :=
  ∑ i, ∑ j, r i * C i j * r j

lemma real_covariance_trace_complement {C : Mat2} (hC : C.PosSemidef) :
    (Matrix.trace C • (1 : Mat2) - C).PosSemidef := by
  have h := hC.mul_mul_conjTranspose_same Mat2.omega
  have hs := (Matrix.isHermitian_iff_isSymm.mp hC.isHermitian).apply 0 1
  have he : Mat2.omega * C * Mat2.omega.conjTranspose = Matrix.trace C • (1 : Mat2) - C := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Mat2.omega, Mat2.ofEntries, Matrix.mul_apply, Matrix.trace,
        Matrix.conjTranspose_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, hs] <;> ring
  rwa [he] at h

lemma rowCovariance_le_trace {C : Mat2} (hC : C.PosSemidef) (r : Quad → ℝ) :
    rowCovariance r C ≤ Matrix.trace C *
      ‖(WithLp.toLp 2 r : EuclideanSpace ℝ Quad)‖^2 := by
  have h := (real_covariance_trace_complement hC).dotProduct_mulVec_nonneg r
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.trace] at h
  simp [rowCovariance, Matrix.trace, PiLp.norm_sq_eq_of_L2,
    Real.norm_eq_abs, sq_abs, Fin.sum_univ_two]
  nlinarith

lemma row_input_energy_bound {n : ℝ} {C : Mat2}
    {d : EuclideanSpace ℝ Quad} (h : QSIInputAdmissible n d C) (r : Quad → ℝ) :
    (∑ i, r i * d i)^2 + rowCovariance r C ≤
      (2*n+1) * ‖(WithLp.toLp 2 r : EuclideanSpace ℝ Quad)‖^2 := by
  let v : EuclideanSpace ℝ Quad := WithLp.toLp 2 r
  have hc := rowCovariance_le_trace (quantumCovariance_real_posSemidef h.1) r
  have he : (∑ i, r i * d i) = inner ℝ v d := by
    simp [v, PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_two, mul_comm]
  rw [he]
  have hi := abs_real_inner_le_norm v d
  have hsq := mul_self_le_mul_self (abs_nonneg (inner ℝ v d)) hi
  simp only [← pow_two, sq_abs, mul_pow] at hsq
  have he := mul_le_mul_of_nonneg_right h.2 (sq_nonneg ‖v‖)
  dsimp [v] at hsq he ⊢
  nlinarith

end Mukanov

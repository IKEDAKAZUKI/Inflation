import Mukanov.QSI.InputEnergy

namespace Mukanov
open scoped MatrixOrder Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The operator acts between genuine Euclidean spaces; a matrix function
space sup norm is not substituted for the source spectral norm. -/
def observationMatrixCLM (A : Matrix ι Quad ℝ) :
    EuclideanSpace ℝ Quad →L[ℝ] EuclideanSpace ℝ ι where
  toFun d := WithLp.toLp 2 (A.mulVec d)
  map_add' d e := by simp [Matrix.mulVec_add]
  map_smul' r d := by simp [Matrix.mulVec_smul]
  cont := by fun_prop

lemma observationMatrixCLM_apply (A : Matrix ι Quad ℝ) (d : EuclideanSpace ℝ Quad) (i : ι) :
    observationMatrixCLM A d i = ∑ k, A i k*d k := rfl

lemma observationMatrixCLM_sq_le (A : Matrix ι Quad ℝ) (d : EuclideanSpace ℝ Quad) :
    ‖observationMatrixCLM A d‖^2 ≤ ‖observationMatrixCLM A‖^2*‖d‖^2 := by
  have h := (observationMatrixCLM A).le_opNorm d
  have hs := mul_self_le_mul_self (norm_nonneg _) h
  simpa only [← pow_two,mul_pow] using hs

lemma observationMatrix_gram_trace (A : Matrix ι Quad ℝ) (B : Mat2) :
    Matrix.trace (A*(B*Matrix.transpose B)*Matrix.transpose A) =
      ∑ k : Quad, ‖observationMatrixCLM A (WithLp.toLp 2 (fun j => B j k))‖^2 := by
  simp only [Matrix.trace,Matrix.diag_apply,PiLp.norm_sq_eq_of_L2,Real.norm_eq_abs,sq_abs,
    observationMatrixCLM_apply,Matrix.mul_apply,Matrix.transpose_apply]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Fin.sum_univ_two]
  ring

lemma observationMatrix_input_trace (B : Mat2) :
    Matrix.trace (B*Matrix.transpose B) =
      ∑ k : Quad, ‖(WithLp.toLp 2 (fun j => B j k) : EuclideanSpace ℝ Quad)‖^2 := by
  simp [Matrix.trace,Matrix.mul_apply,Matrix.transpose_apply,PiLp.norm_sq_eq_of_L2,
    Real.norm_eq_abs,sq_abs,Fin.sum_univ_two]
  ring

/-- Exact source operator-norm energy bound; the Frobenius bound is not used
in its place. This covers all PSD inputs, including singular covariance. -/
theorem observationMatrix_covariance_energy (A : Matrix ι Quad ℝ)
    {C : Mat2} (hC : C.PosSemidef) (d : EuclideanSpace ℝ Quad) :
    Matrix.trace (A*C*Matrix.transpose A)+‖observationMatrixCLM A d‖^2 ≤
      ‖observationMatrixCLM A‖^2*(Matrix.trace C+‖d‖^2) := by
  let B := CFC.sqrt C
  have hB : B.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg C)
  have hBt : Matrix.transpose B=B := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hB.isHermitian.eq
  have hBB : B*Matrix.transpose B=C := by
    rw [hBt]
    exact CFC.sqrt_mul_sqrt_self C hC.nonneg
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun k _ =>
    observationMatrixCLM_sq_le A (WithLp.toLp 2 (fun j => B j k)))
  rw [← Finset.mul_sum,← observationMatrix_gram_trace,← observationMatrix_input_trace,hBB] at hsum
  have hmean := observationMatrixCLM_sq_le A d
  nlinarith

/-- The manuscript Gaussian energy set implies the same bound with 2n+1. -/
theorem observationMatrix_admissible_energy (A : Matrix ι Quad ℝ) {n : ℝ}
    {C : Mat2} {d : EuclideanSpace ℝ Quad} (hin : QSIInputAdmissible n d C) :
    Matrix.trace (A*C*Matrix.transpose A)+‖observationMatrixCLM A d‖^2 ≤
      (2*n+1)*‖observationMatrixCLM A‖^2 := by
  have h := observationMatrix_covariance_energy A (quantumCovariance_real_posSemidef hin.1) d
  have hb := mul_le_mul_of_nonneg_left hin.2 (sq_nonneg ‖observationMatrixCLM A‖)
  nlinarith

/-- Separate Frobenius upper bound, not an equality for leading/matched
protocol response matrices. -/
theorem observationMatrixCLM_le_row_sum (A : Matrix ι Quad ℝ) :
    ‖observationMatrixCLM A‖^2 ≤
      ∑ i, ‖(WithLp.toLp 2 (A i) : EuclideanSpace ℝ Quad)‖^2 := by
  let R := ∑ i, ‖(WithLp.toLp 2 (A i) : EuclideanSpace ℝ Quad)‖^2
  have hn : 0 ≤ R := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hb : ‖observationMatrixCLM A‖ ≤ Real.sqrt R := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg R)
    intro d
    have hsq : ‖observationMatrixCLM A d‖^2 ≤ R*‖d‖^2 := by
      simp only [PiLp.norm_sq_eq_of_L2,Real.norm_eq_abs,sq_abs,observationMatrixCLM_apply]
      change (∑ i, (∑ j, A i j*d j)^2) ≤ R*(∑ j, d j^2)
      unfold R
      simp only [PiLp.norm_sq_eq_of_L2,Real.norm_eq_abs,sq_abs,Finset.sum_mul]
      exact Finset.sum_le_sum (fun i _ => by
        simpa only [Finset.sum_mul] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A i) d)
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg R) (norm_nonneg d))).mp
    rw [mul_pow,Real.sq_sqrt hn]
    exact hsq
  have hr := Real.sq_sqrt hn
  nlinarith [norm_nonneg (observationMatrixCLM A)]

end Mukanov

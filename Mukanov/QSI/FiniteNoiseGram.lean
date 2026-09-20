import Mukanov.QSI.JointGaussian

namespace Mukanov
open MeasureTheory Set
open scoped Matrix.Norms.L2Operator

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ]

def finiteMatrixEntryCLM (i j : ι) : Matrix ι ι ℝ →L[ℝ] ℝ where
  toFun A := A i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by fun_prop

lemma finiteMatrix_integral_entry (K : ℝ → Matrix ι ι ℝ) (hK : Continuous K)
    (a b : ℝ) (i j : ι) :
    (∫ s in a..b, K s) i j = ∫ s in a..b, K s i j := by
  exact ((finiteMatrixEntryCLM i j).intervalIntegral_comp_comm (hK.intervalIntegrable a b)).symm

def finiteMatrixSubmatrixCLM (sel : κ → ι) : Matrix ι ι ℝ →L[ℝ] Matrix κ κ ℝ where
  toFun A := A.submatrix sel sel
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by unfold Matrix.submatrix; fun_prop

@[simp] theorem finiteMatrixSubmatrixCLM_apply (sel : κ → ι) (A : Matrix ι ι ℝ) :
    finiteMatrixSubmatrixCLM sel A = A.submatrix sel sel := rfl

lemma covariance_congruence_submatrix (R : Matrix ι Quad ℝ) (D : Mat2) (sel : κ → ι) :
    (R * D * Matrix.transpose R).submatrix sel sel =
      R.submatrix sel id * D * Matrix.transpose (R.submatrix sel id) := by
  ext i j
  simp [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.transpose_apply]

lemma finiteNoiseGram_kernel_continuous (D : Mat2) {K : ℝ → Matrix ι Quad ℝ}
    (hK : Continuous K) : Continuous (fun s => K s * D * Matrix.transpose (K s)) :=
  by fun_prop

/-- A finite observation marginal commutes with the continuous shared-noise
Gram integral. This preserves its exact cross-covariance block. -/
theorem finiteNoiseGram_submatrix (D : Mat2) {K : ℝ → Matrix ι Quad ℝ}
    (hK : Continuous K) (T : ℝ) (sel : κ → ι) :
    (finiteNoiseGram D K T).submatrix sel sel =
      finiteNoiseGram D (fun s => (K s).submatrix sel id) T := by
  have hc := finiteNoiseGram_kernel_continuous D hK
  have h := (finiteMatrixSubmatrixCLM sel).intervalIntegral_comp_comm
    (μ := volume) (hc.intervalIntegrable 0 T)
  calc
    _ = ∫ s in (0:ℝ)..T, (K s * D * Matrix.transpose (K s)).submatrix sel sel := by
      simpa only [finiteNoiseGram, finiteMatrixSubmatrixCLM_apply] using h.symm
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro s _
      exact covariance_congruence_submatrix (K s) D sel

@[simp] theorem finiteNoiseGram_zero_kernel (D : Mat2) (T : ℝ) :
    finiteNoiseGram D (fun _ => (0 : Matrix ι Quad ℝ)) T = 0 := by
  simp [finiteNoiseGram]

/-- Continuous lag kernels split into independent past and new-noise intervals.
No time discretization is used, and zero-length intervals are included. -/
theorem finiteNoiseGram_shift (D : Mat2) {K : ℝ → Matrix ι Quad ℝ}
    (hK : Continuous K) (u h : ℝ) :
    finiteNoiseGram D (fun s => K (s+h)) u + finiteNoiseGram D K h =
      finiteNoiseGram D K (u+h) := by
  let F : ℝ → Matrix ι ι ℝ := fun s => K s * D * Matrix.transpose (K s)
  have hc : Continuous F := finiteNoiseGram_kernel_continuous D hK
  have hs := intervalIntegral.integral_comp_add_right F h (a := 0) (b := u)
  rw [zero_add] at hs
  change (∫ s in (0:ℝ)..u, F (s+h)) + (∫ s in (0:ℝ)..h, F s) =
    ∫ s in (0:ℝ)..u+h, F s
  rw [hs, add_comm]
  exact intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 h)
    (hc.intervalIntegrable h (u+h))

end Mukanov

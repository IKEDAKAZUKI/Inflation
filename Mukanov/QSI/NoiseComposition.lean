import Mukanov.QSI.Noise
import Mathlib.Analysis.CStarAlgebra.Matrix

namespace Mukanov
open MeasureTheory Set Filter Topology
open scoped Matrix.Norms.L2Operator

/-- Coordinate evaluation is a continuous linear map in the operator topology. -/
def matrix2EntryCLM (i j : Fin 2) : Mat2 →L[ℝ] ℝ where
  toFun A := A i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by fun_prop

lemma matrix2_integral_entry (K : ℝ → Mat2) (hK : Continuous K) (a b : ℝ) (i j : Fin 2) :
    (∫ t in a..b,K t) i j = ∫ t in a..b,(K t) i j := by
  exact ((matrix2EntryCLM i j).intervalIntegral_comp_comm (hK.intervalIntegrable a b)).symm

/-- A fixed congruence is linear in the covariance, independently of any
Hamiltonian or symplectic property of the matrix. -/
def matrix2CongruenceCLM (C : Mat2) : Mat2 →L[ℝ] Mat2 where
  toFun A := C*A*C.transpose
  map_add' A B := by simp only [Matrix.mul_add,Matrix.add_mul]
  map_smul' r A := by simp only [Matrix.mul_smul,Matrix.smul_mul,RingHom.id_apply]
  cont := by fun_prop

lemma qsiXMatrix_continuous (mu : ℝ) : Continuous (qsiXMatrix mu) := by
  letI : NormedAlgebra ℚ Mat2 := NormedAlgebra.restrictScalars ℚ ℝ Mat2
  exact NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)

lemma qsiNoiseKernel_continuous (mu : ℝ) (D : Mat2) :
    Continuous (fun t => qsiXMatrix mu t*D*(qsiXMatrix mu t).transpose) := by
  have ht : Continuous (fun t => (qsiXMatrix mu t).transpose) := by
    simpa only [Mat2.transpose] using (qsiXMatrix_continuous mu).matrix_transpose
  exact ((qsiXMatrix_continuous mu).mul continuous_const).mul ht

/-- The existing entrywise noise is the genuine matrix-valued Bochner integral. -/
theorem qsiNoise_eq_integral (mu N : ℝ) (D : Mat2) :
    qsiNoise mu N D=∫ t in (0:ℝ)..N,qsiXMatrix mu t*D*(qsiXMatrix mu t).transpose := by
  ext i j
  exact (matrix2_integral_entry _ (qsiNoiseKernel_continuous mu D) 0 N i j).symm

lemma qsiNoiseKernel_shift (mu s h : ℝ) (D : Mat2) :
    qsiXMatrix mu (s+h)*D*(qsiXMatrix mu (s+h)).transpose=
      qsiXMatrix mu h*(qsiXMatrix mu s*D*(qsiXMatrix mu s).transpose)*
        (qsiXMatrix mu h).transpose := by
  rw [qsiXMatrix_semigroup]
  simp only [Mat2.transpose,Matrix.transpose_mul,mul_assoc]

/-- Exact noise composition from interval splitting and the actual X(s).
This algebraic integral identity is valid for all real times; CP is separate. -/
theorem qsiNoise_semigroup (mu N h : ℝ) (D : Mat2) :
    qsiNoise mu (N+h) D=qsiNoise mu h D+
      qsiXMatrix mu h*qsiNoise mu N D*(qsiXMatrix mu h).transpose := by
  let K : ℝ → Mat2 := fun t => qsiXMatrix mu t*D*(qsiXMatrix mu t).transpose
  have hc : Continuous K := qsiNoiseKernel_continuous mu D
  simp only [qsiNoise_eq_integral]
  have hshift : (∫ t in h..N+h,K t)=
      ∫ t in (0:ℝ)..N,qsiXMatrix mu h*K t*(qsiXMatrix mu h).transpose := by
    have he := intervalIntegral.integral_comp_add_right K h (a := 0) (b := N)
    rw [zero_add] at he
    rw [← he]
    apply intervalIntegral.integral_congr
    intro t _
    exact qsiNoiseKernel_shift mu t h D
  calc
    (∫ t in (0:ℝ)..N+h,K t) = (∫ t in (0:ℝ)..h,K t)+(∫ t in h..N+h,K t) :=
      (intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 h) (hc.intervalIntegrable h (N+h))).symm
    _ = (∫ t in (0:ℝ)..h,K t)+
        (∫ t in (0:ℝ)..N,qsiXMatrix mu h*K t*(qsiXMatrix mu h).transpose) := by rw [hshift]
    _ = _ := by
      congr 1
      exact (matrix2CongruenceCLM (qsiXMatrix mu h)).intervalIntegral_comp_comm (hc.intervalIntegrable 0 N)

end Mukanov

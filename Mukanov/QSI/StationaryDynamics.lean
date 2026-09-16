import Mukanov.QSI.NoiseCP
import Mukanov.QSI.StationaryCovariance
import Mathlib.Analysis.SpecialFunctions.Exponential

namespace Mukanov
open MeasureTheory Set Filter Topology
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

def matrix2TransposeCLM : Mat2 →L[ℝ] Mat2 where
  toFun := Matrix.transpose
  map_add' _ _ := Matrix.transpose_add _ _
  map_smul' _ _ := rfl
  cont := by fun_prop

lemma qsiXMatrix_zero (mu : ℝ) : qsiXMatrix mu 0=1 := by simp [qsiXMatrix]
lemma qsiXMatrix_hasDerivAt_right (mu t : ℝ) :
    HasDerivAt (qsiXMatrix mu) (qsiXMatrix mu t*qsiDrift mu) t := by
  exact hasDerivAt_exp_smul_const (qsiDrift mu) t

/-- The stationary algebraic Lyapunov solution is connected to the actual
noise integral, with no stationarity or integral identity supplied as data. -/
theorem qsiNoise_eq_lyapunov_difference (mu N : ℝ) (D S : Mat2)
    (hL : qsiDrift mu*S+S*(qsiDrift mu).transpose+D=0) :
    qsiNoise mu N D=S-qsiXMatrix mu N*S*(qsiXMatrix mu N).transpose := by
  have hAD : qsiDrift mu*S+S*(qsiDrift mu).transpose= -D := eq_neg_of_add_eq_zero_left hL
  have hd (t : ℝ) : HasDerivAt
      (fun u => S-qsiXMatrix mu u*S*(qsiXMatrix mu u).transpose)
      (qsiXMatrix mu t*D*(qsiXMatrix mu t).transpose) t := by
    have hx := qsiXMatrix_hasDerivAt_right mu t
    have hxt : HasDerivAt (fun u => (qsiXMatrix mu u).transpose)
        (qsiXMatrix mu t*qsiDrift mu).transpose t :=
      matrix2TransposeCLM.hasFDerivAt.comp_hasDerivAt t hx
    have hp := (hx.mul_const S).mul hxt
    have he : (qsiXMatrix mu t*qsiDrift mu)*S*(qsiXMatrix mu t).transpose+
        (qsiXMatrix mu t*S)*(qsiXMatrix mu t*qsiDrift mu).transpose =
        -(qsiXMatrix mu t*D*(qsiXMatrix mu t).transpose) := by
      simp only [Mat2.transpose,Matrix.transpose_mul]
      calc
        _ = qsiXMatrix mu t*(qsiDrift mu*S+S*(qsiDrift mu).transpose)*
            (qsiXMatrix mu t).transpose := by noncomm_ring
        _ = _ := by rw [hAD]; noncomm_ring
    rw [he] at hp
    change HasDerivAt ((fun _ : ℝ => S) -
      ((fun u => qsiXMatrix mu u*S) * (fun u => (qsiXMatrix mu u).transpose))) _ t
    simpa only [zero_sub, neg_neg] using (hasDerivAt_const t S).sub hp
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hd t) ((qsiNoiseKernel_continuous mu D).intervalIntegrable 0 N)
  rw [← qsiNoise_eq_integral] at hf
  simpa only [qsiXMatrix_zero,Mat2.transpose,Matrix.transpose_one,one_mul,mul_one,
    sub_self,sub_zero] using hf

theorem qsiNoise_stationary_formula {mu : ℝ} (hmu : mu ≠ 0) (a b c N : ℝ) :
    qsiNoise mu N (qsiDiffusionMatrix a b c)=qsiStationaryCovariance mu a b c-
      qsiXMatrix mu N*qsiStationaryCovariance mu a b c*(qsiXMatrix mu N).transpose :=
  qsiNoise_eq_lyapunov_difference mu N _ _ (qsiStationaryCovariance_lyapunov hmu)

/-- Exact stationary determinant identity, retaining the manuscript mu factors. -/
theorem qsiStationaryCovariance_det {mu : ℝ} (hmu : mu ≠ 0) (a b c : ℝ) :
    Matrix.det (qsiStationaryCovariance mu a b c)=
      Matrix.det (qsiDiffusionMatrix a b c)/(4*mu^2)+(c+mu^2*a+3*b)^2/(36*mu^2) := by
  simp [qsiStationaryCovariance,qsiDiffusionMatrix,Mat2.ofEntries,Matrix.det_fin_two]
  field_simp [hmu]
  <;> ring

lemma qsiInfinitesimalCP_det (a b c : ℝ) :
    Matrix.det (qsiInfinitesimalCP (qsiDiffusionMatrix a b c))=
      ((Matrix.det (qsiDiffusionMatrix a b c)-9/4:ℝ):ℂ) := by
  simp [qsiInfinitesimalCP,qsiDiffusionMatrix,Mat2.ofEntries,complexify2,Mat2.omega,Matrix.det_fin_two]
  ring_nf
  norm_num [Complex.I_sq] <;> ring

theorem qsi_diffusion_det_lower {a b c : ℝ}
    (hCP : (qsiInfinitesimalCP (qsiDiffusionMatrix a b c)).PosSemidef) :
    (9/4:ℝ) ≤ Matrix.det (qsiDiffusionMatrix a b c) := by
  have hd := hCP.det_nonneg
  rw [qsiInfinitesimalCP_det] at hd
  have hh : 0 ≤ Matrix.det (qsiDiffusionMatrix a b c)-9/4 := by exact_mod_cast hd
  linarith

theorem qsi_stationary_det_strict {mu a b c : ℝ} (hmu : 0 < mu) (hlight : mu < 3/2)
    (hCP : (qsiInfinitesimalCP (qsiDiffusionMatrix a b c)).PosSemidef) :
    (1/4:ℝ)<Matrix.det (qsiStationaryCovariance mu a b c) := by
  rw [qsiStationaryCovariance_det (ne_of_gt hmu)]
  have hd := qsi_diffusion_det_lower hCP
  have hm : 0 < mu^2 := sq_pos_of_pos hmu
  have hfirst : (1/4:ℝ)<Matrix.det (qsiDiffusionMatrix a b c)/(4*mu^2) := by
    apply (lt_div_iff₀ (by positivity : 0<4*mu^2)).mpr
    nlinarith
  exact hfirst.trans_le (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (by positivity)))

end Mukanov

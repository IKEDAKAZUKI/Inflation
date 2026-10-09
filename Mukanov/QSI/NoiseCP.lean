import Mukanov.QSI.NoiseComposition
import Mukanov.QSI.ResponseDeterminant
import Mukanov.Gaussian.CompletePositivity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace Mukanov
open MeasureTheory Set Filter Topology
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

/-- Real-linear complexification commutes with the genuine Bochner integral. -/
def complexify2CLM : Mat2 →L[ℝ] CMat2 where
  toFun := complexify2
  map_add' A B := complexify2_add A B
  map_smul' r A := by ext i j; simp [complexify2]
  cont := by unfold complexify2; fun_prop

lemma complexMatrix_interval_psd {K : ℝ → CMat2} {a b : ℝ}
    (hK : Continuous K) (hab : a≤b) (hpos : ∀ t∈Icc a b,(K t).PosSemidef) :
    (∫ t in a..b,K t).PosSemidef := by
  have _hi : IntervalIntegrable K volume a b := hK.intervalIntegrable a b
  apply Matrix.nonneg_iff_posSemidef.mp
  rw [intervalIntegral.integral_of_le hab]
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact (hpos t ⟨ht.1.le,ht.2⟩).nonneg

lemma qsiXMatrix_omega (mu s : ℝ) :
    qsiXMatrix mu s*Mat2.omega*(qsiXMatrix mu s).transpose=Real.exp (-3*s) • Mat2.omega := by
  calc
    _ = Matrix.det (qsiXMatrix mu s) • Mat2.omega := Mat2.mul_omega_mul_transpose _
    _ = _ := by rw [qsiXMatrix_det]

noncomputable def qsiInfinitesimalCP (D : Mat2) : CMat2 :=
  complexify2 D+(3*Complex.I/2) • complexify2 Mat2.omega

noncomputable def qsiCPKernel (mu : ℝ) (D : Mat2) (s : ℝ) : CMat2 :=
  complexify2 (qsiXMatrix mu s)*qsiInfinitesimalCP D*
    (complexify2 (qsiXMatrix mu s)).conjTranspose

lemma qsiCPKernel_continuous (mu : ℝ) (D : Mat2) : Continuous (qsiCPKernel mu D) := by
  have hc : Continuous (fun s => complexify2 (qsiXMatrix mu s)) :=
    complexify2CLM.continuous.comp (qsiXMatrix_continuous mu)
  exact (hc.mul continuous_const).mul hc.matrix_conjTranspose

lemma qsiCPKernel_split (mu s : ℝ) (D : Mat2) :
    qsiCPKernel mu D s = complexify2 (qsiXMatrix mu s*D*(qsiXMatrix mu s).transpose)+
      (3*Complex.I/2) • complexify2 (Real.exp (-3*s) • Mat2.omega) := by
  unfold qsiCPKernel qsiInfinitesimalCP
  rw [complexify2_conjTranspose,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul]
  simp only [← complexify2_mul]
  rw [qsiXMatrix_omega]

lemma qsi_decay_integral (N : ℝ) :
    (∫ s in (0:ℝ)..N,Real.exp (-3*s))=(1-Real.exp (-3*N))/3 := by
  rw [intervalIntegral.integral_comp_mul_left Real.exp (by norm_num : (-3:ℝ)≠0),integral_exp]
  norm_num
  ring

/-- The quantum CP defect is the integral of the transported microscopic defect. -/
theorem qsi_gaussianCP_integral (mu N : ℝ) (D : Mat2) (hD : D.IsSymm) :
    gaussianCPMatrix (qsiPatchGaussianData mu N D hD)=
      ∫ s in (0:ℝ)..N,qsiCPKernel mu D s := by
  let K : ℝ → Mat2 := fun s => qsiXMatrix mu s*D*(qsiXMatrix mu s).transpose
  let O : ℝ → Mat2 := fun s => Real.exp (-3*s) • Mat2.omega
  have hK : Continuous K := qsiNoiseKernel_continuous mu D
  have hO : Continuous O := by dsimp [O]; fun_prop
  have hKC : Continuous (fun s => complexify2 (K s)) := complexify2CLM.continuous.comp hK
  have hOC : Continuous (fun s => (3*Complex.I/2) • complexify2 (O s)) := by
    exact (continuous_const : Continuous (fun _ : ℝ => (3*Complex.I/2 : ℂ))).smul
      (show Continuous (fun s : ℝ => complexify2 (O s)) from complexify2CLM.continuous.comp hO)
  have he : (fun s => qsiCPKernel mu D s)=
      fun s => complexify2 (K s)+(3*Complex.I/2) • complexify2 (O s) := by
    funext s; exact qsiCPKernel_split mu s D
  rw [he,intervalIntegral.integral_add (hKC.intervalIntegrable 0 N) (hOC.intervalIntegrable 0 N),
    intervalIntegral.integral_smul]
  have hkint : (∫ s in (0:ℝ)..N,complexify2 (K s))=complexify2 (∫ s in (0:ℝ)..N,K s) :=
    complexify2CLM.intervalIntegral_comp_comm (μ := volume) (hK.intervalIntegrable 0 N)
  have hoint : (∫ s in (0:ℝ)..N,complexify2 (O s))=complexify2 (∫ s in (0:ℝ)..N,O s) :=
    complexify2CLM.intervalIntegral_comp_comm (μ := volume) (hO.intervalIntegrable 0 N)
  rw [hkint,hoint,← qsiNoise_eq_integral]
  have hoi : (∫ s in (0:ℝ)..N,O s)=((1-Real.exp (-3*N))/3) • Mat2.omega := by
    dsimp [O]
    rw [intervalIntegral.integral_smul_const,qsi_decay_integral]
  rw [hoi]
  change complexify2 (qsiNoise mu N D)+(Complex.I/2) • complexify2
      (Mat2.omega-qsiXMatrix mu N*Mat2.omega*(qsiXMatrix mu N).transpose)=_
  rw [qsiXMatrix_omega]
  have hd : Mat2.omega-Real.exp (-3*N) • Mat2.omega=(1-Real.exp (-3*N)) • Mat2.omega := by module
  rw [hd]
  simp only [complexify2_smul_real,smul_smul]
  congr 1
  congr 1
  push_cast
  ring

/-- Actual finite-time Gaussian CP for nonnegative time. The hypothesis is
microscopic diffusion positivity, not a finite-time CP conclusion. -/
theorem qsiPatchGaussianData_cp (mu N : ℝ) (D : Mat2) (hD : D.IsSymm)
    (hN : 0≤N) (hCP : (qsiInfinitesimalCP D).PosSemidef) :
    IsGaussianCP (qsiPatchGaussianData mu N D hD) := by
  unfold IsGaussianCP
  rw [qsi_gaussianCP_integral]
  apply complexMatrix_interval_psd (qsiCPKernel_continuous mu D) hN
  intro s _hs
  exact hCP.mul_mul_conjTranspose_same (complexify2 (qsiXMatrix mu s))

end Mukanov

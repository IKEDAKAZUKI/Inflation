import Inflation.Bosonic.RegularGaussianChannels

/-! Actual isotropic postprocessing regularizes a singular noise matrix.
Only a scalar determinant limit is taken. No limit of output moments or
unbounded observables is assumed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open FockTraceClass Filter Topology
open scoped ComplexOrder

def inflatedGaussianNoise (Y : Mat2) (eps : ℝ) : Mat2 := Y+eps • (1 : Mat2)

lemma inflated_noise_det (Y : Mat2) (eps : ℝ) :
    Matrix.det (inflatedGaussianNoise Y eps)=
      Matrix.det Y+eps*(Y 0 0+Y 1 1)+eps^2 := by
  simp [inflatedGaussianNoise,Matrix.det_fin_two]
  ring

lemma inflated_noise_psd (Y : Mat2) (hY : Y.PosSemidef) (eps : ℝ) (he : 0 ≤ eps) :
    (inflatedGaussianNoise Y eps).PosSemidef := hY.add (Matrix.PosSemidef.one.smul he)

lemma inflated_noise_det_monotone (Y : Mat2) (hY : Y.PosSemidef)
    (eps : ℝ) (he : 0 ≤ eps) : Matrix.det Y ≤ Matrix.det (inflatedGaussianNoise Y eps) := by
  rw [inflated_noise_det]
  have h0 := hY.diag_nonneg (i:=0)
  have h1 := hY.diag_nonneg (i:=1)
  have hp := mul_nonneg he (add_nonneg h0 h1)
  nlinarith [sq_nonneg eps]

lemma inflated_noise_det_positive (Y : Mat2) (hY : Y.PosSemidef)
    (eps : ℝ) (he : 0 < eps) : 0 < Matrix.det (inflatedGaussianNoise Y eps) := by
  rw [inflated_noise_det]
  have h0 := hY.diag_nonneg (i:=0)
  have h1 := hY.diag_nonneg (i:=1)
  have hp := mul_nonneg he.le (add_nonneg h0 h1)
  nlinarith [hY.det_nonneg,sq_pos_of_pos he]

def inflatedGaussianData (Phi : GaussianChannel1) (eps : ℝ) : GaussianChannel1 where
  X := Phi.X
  Y := inflatedGaussianNoise Phi.Y eps
  y_symm := by
    apply Matrix.IsSymm.ext
    intro i j
    simp only [inflatedGaussianNoise,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    rw [Phi.y_symm.apply i j]
    congr 1
    simp only [Matrix.one_apply,eq_comm]

lemma inflated_gaussian_physical (Phi : GaussianChannel1) (hCP : Phi.Physical)
    (eps : ℝ) (he : 0 ≤ eps) : (inflatedGaussianData Phi eps).Physical := by
  have hY := GaussianChannel1.physical_implies_noisePSD Phi hCP
  apply GaussianChannel1.noisePSD_CPScalar_implies_physical _ (inflated_noise_psd Phi.Y hY eps he)
  exact (GaussianChannel1.physical_implies_CPScalar Phi hCP).trans
    (Real.sqrt_le_sqrt (inflated_noise_det_monotone Phi.Y hY eps he))

def isotropicNoiseChannel (eps : ℝ) (he : 0 ≤ eps) : FockChannel ℕ ℕ :=
  canonicalLossAmplifier 1 eps (by norm_num) (by simpa using he)

/-- The regularizer itself is an actual complete trace-preserving channel. -/
theorem isotropic_noise_weyl (eps : ℝ) (he : 0 ≤ eps) :
    ActualGaussianWeylLaw (isotropicNoiseChannel eps he) 1 (eps • (1 : Mat2)) := by
  simpa only [isotropicNoiseChannel,Real.sqrt_one,one_smul] using
    canonical_loss_amplifier_gaussian_law 1 eps (by norm_num) (by simpa using he)

theorem actual_gaussian_noise_postprocessing (C : FockChannel ℕ ℕ) (Phi : GaussianChannel1)
    (hC : ActualGaussianWeylLaw C Phi.X Phi.Y) (eps : ℝ) (he : 0 ≤ eps) :
    ActualGaussianWeylLaw ((isotropicNoiseChannel eps he).comp C)
      (inflatedGaussianData Phi eps).X (inflatedGaussianData Phi eps).Y := by
  have h := actual_gaussian_weyl_comp _ _ _ _ _ _ hC (isotropic_noise_weyl eps he)
  simpa only [Matrix.one_mul,Matrix.mul_one,Matrix.transpose_one,inflatedGaussianData,
    inflatedGaussianNoise,add_comm] using h

/-- Original scalar threshold recovered from all positive regularizations.
This step uses only determinant and square-root continuity at eps=0. -/
theorem gaussian_threshold_of_regularizations (X Y : Mat2)
    (h : ∀ eps : ℝ, 0 < eps →
      (1+|Matrix.det X|)/2 ≤ Real.sqrt (Matrix.det (inflatedGaussianNoise Y eps))) :
    (1+|Matrix.det X|)/2 ≤ Real.sqrt (Matrix.det Y) := by
  have hc : Continuous (fun eps : ℝ => Real.sqrt (Matrix.det (inflatedGaussianNoise Y eps))) := by
    simp only [inflated_noise_det]
    fun_prop
  have ht : Tendsto (fun eps : ℝ => Real.sqrt (Matrix.det (inflatedGaussianNoise Y eps)))
      (𝓝[>] 0) (𝓝 (Real.sqrt (Matrix.det Y))) := by
    have hz := (hc.continuousAt (x:=0)).continuousWithinAt (s:=Set.Ioi (0:ℝ))
    simpa only [inflatedGaussianNoise,zero_smul,add_zero] using hz.tendsto
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with eps he
  exact h eps he

end Inflation.Bosonic

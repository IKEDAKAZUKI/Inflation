import Mukanov.QSI.StationaryPhysical
import Mukanov.Gaussian.PolynomialWitness

/-! ## EBOnset -/

namespace Mukanov
open Filter Topology Set
open scoped Matrix.Norms.L2Operator ComplexOrder

/-- Root-free Gaussian threshold along the actual QSI noise integral. -/
noncomputable def qsiEBWitness (mu a b c N : ℝ) : ℝ :=
  (1 + Real.exp (-3*N))^2 - 4 * Matrix.det (qsiNoise mu N (qsiDiffusionMatrix a b c))

theorem qsiEBWitness_eq (mu a b c N : ℝ) :
    gaussianWitness (qsiPatchGaussianData mu N (qsiDiffusionMatrix a b c)
      (qsiDiffusionMatrix_isSymm a b c)) = qsiEBWitness mu a b c N := by
  change (1 + Matrix.det (qsiXMatrix mu N))^2 -
    4 * Matrix.det (qsiNoise mu N (qsiDiffusionMatrix a b c)) = _
  rw [qsiXMatrix_det]
  rfl

@[simp] theorem qsiEBWitness_zero (mu a b c : ℝ) : qsiEBWitness mu a b c 0 = 4 := by
  norm_num [qsiEBWitness]

theorem qsiEBWitness_continuous {mu : ℝ} (hmu : mu ≠ 0) (a b c : ℝ) :
    Continuous (qsiEBWitness mu a b c) := by
  have hx := qsiXMatrix_continuous mu
  have hy : Continuous (fun N => qsiNoise mu N (qsiDiffusionMatrix a b c)) := by
    simp only [qsiNoise_stationary_formula hmu]
    exact continuous_const.sub ((hx.mul continuous_const).mul hx.matrix_transpose)
  unfold qsiEBWitness
  fun_prop

theorem qsiEBWitness_tendsto {mu : ℝ} (hmu : 0 < mu) (hl : mu < 3/2) (a b c : ℝ) :
    Tendsto (qsiEBWitness mu a b c) atTop
      (𝓝 (1 - 4 * Matrix.det (qsiStationaryCovariance mu a b c))) := by
  unfold qsiEBWitness
  have hc : Continuous (fun A : Mat2 => Matrix.det A) := by
    simp only [Matrix.det_fin_two]
    fun_prop
  have hd := (hc.tendsto _).comp (qsiNoise_tendsto_stationary hmu hl a b c)
  have ht : Tendsto (fun N : ℝ => (-3 : ℝ)*N) atTop atBot :=
    Filter.Tendsto.const_mul_atTop_of_neg (by norm_num) tendsto_id
  have he : Tendsto (fun N : ℝ => Real.exp (-3*N)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ht
  have h1 : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hh := ((h1.add he).pow 2).sub (hd.const_mul 4)
  simpa only [qsiEBWitness, Function.comp_def, add_zero, one_pow] using hh

/-- A strict stationary determinant margin gives eventual Gaussian EB.
This is a matrix criterion, not a theorem about normal channels on Fock space. -/
theorem qsi_eventually_gaussianEB {mu a b c : ℝ} (hmu : 0 < mu) (hl : mu < 3/2)
    (hCP : (qsiInfinitesimalCP (qsiDiffusionMatrix a b c)).PosSemidef) :
    ∀ᶠ N in atTop, (qsiPatchGaussianData mu N (qsiDiffusionMatrix a b c)
      (qsiDiffusionMatrix_isSymm a b c)).GaussianEBScalar := by
  have hneg : 1 - 4 * Matrix.det (qsiStationaryCovariance mu a b c) < 0 := by
    nlinarith [qsi_stationary_det_strict hmu hl hCP]
  have ht := (qsiEBWitness_tendsto hmu hl a b c).eventually (gt_mem_nhds hneg)
  filter_upwards [ht, eventually_ge_atTop (0 : ℝ)] with N hn hN
  have hc := qsiPatchGaussianData_cp mu N (qsiDiffusionMatrix a b c)
    (qsiDiffusionMatrix_isSymm a b c) hN hCP
  apply (physical_gaussianEB_iff_witness_nonpos
    (⟨qsiPatchGaussianData mu N (qsiDiffusionMatrix a b c)
      (qsiDiffusionMatrix_isSymm a b c)⟩ : GaussianChannel1) hc).mpr
  rw [qsiEBWitness_eq]
  exact hn.le

/-- The actual threshold has a finite positive crossing. This theorem does
not claim that the crossing is unique or identify a numerical crossing time. -/
theorem qsi_gaussian_threshold_crossing {mu a b c : ℝ} (hmu : 0 < mu) (hl : mu < 3/2)
    (hCP : (qsiInfinitesimalCP (qsiDiffusionMatrix a b c)).PosSemidef) :
    ∃ N > 0, qsiEBWitness mu a b c N = 0 := by
  have hneg : 1 - 4 * Matrix.det (qsiStationaryCovariance mu a b c) < 0 := by
    nlinarith [qsi_stationary_det_strict hmu hl hCP]
  have ht := (qsiEBWitness_tendsto hmu hl a b c).eventually (gt_mem_nhds hneg)
  obtain ⟨T, hT, hn⟩ := ((eventually_gt_atTop (0 : ℝ)).and ht).exists
  have hzero : 0 ∈ Icc (qsiEBWitness mu a b c T) (qsiEBWitness mu a b c 0) := by
    constructor
    · exact hn.le
    · rw [qsiEBWitness_zero]; norm_num
  obtain ⟨N, hN, hz⟩ := intermediate_value_Icc' hT.le
    (qsiEBWitness_continuous hmu.ne' a b c).continuousOn hzero
  refine ⟨N, ?_, hz⟩
  have hne : N ≠ 0 := by
    intro heq
    rw [heq, qsiEBWitness_zero] at hz
    norm_num at hz
  exact lt_of_le_of_ne hN.1 (Ne.symm hne)

end Mukanov


/-! ## Unique QSI Gaussian threshold -/

namespace Mukanov
open Filter Topology Set
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

/-- Trace pairing of real PSD matrices, derived by a Gram factorization. -/
theorem real_psd_trace_mul_nonneg {A B : Mat2} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ Matrix.trace (A * B) := by
  obtain ⟨C,hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  have hp := (hA.mul_mul_conjTranspose_same C).trace_nonneg
  rw [← Matrix.trace_mul_cycle A C.conjTranspose C, Matrix.mul_assoc] at hp
  simpa only [hC, Matrix.star_eq_conjTranspose] using hp

/-- Determinant is monotone under addition of a PSD two-dimensional covariance. -/
theorem real_fin2_det_add_mono {A B : Mat2} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    Matrix.det A ≤ Matrix.det (A+B) := by
  have hAdj : (Mat2.omega * B * Mat2.omega.transpose).PosSemidef := by
    simpa only [Mat2.transpose, Matrix.conjTranspose_eq_transpose_of_trivial] using hB.mul_mul_conjTranspose_same Mat2.omega
  have hp := real_psd_trace_mul_nonneg hA hAdj
  have hs := (Matrix.isHermitian_iff_isSymm.mp hB.isHermitian).apply 0 1
  have hid : Matrix.det (A+B) - Matrix.det A = Matrix.det B +
      Matrix.trace (A * (Mat2.omega * B * Mat2.omega.transpose)) := by
    simp [Matrix.det_fin_two, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two,
      Mat2.transpose, Matrix.transpose_apply, Matrix.vecMul, dotProduct, Mat2.omega, hs]
    ring
  linarith [hB.det_nonneg]

/-- Monotone determinant of the actual QSI noise on nonnegative time. -/
theorem qsiNoise_det_monotone {mu a b c : ℝ}
    (hCP : (qsiInfinitesimalCP (qsiDiffusionMatrix a b c)).PosSemidef) :
    MonotoneOn (fun N => Matrix.det (qsiNoise mu N (qsiDiffusionMatrix a b c))) (Ici 0) := by
  have hy : ∀ t ≥ 0, (qsiNoise mu t (qsiDiffusionMatrix a b c)).PosSemidef := by
    intro t ht
    exact GaussianChannel1.physical_implies_noisePSD
      (⟨qsiPatchGaussianData mu t (qsiDiffusionMatrix a b c)
        (qsiDiffusionMatrix_isSymm a b c)⟩ : GaussianChannel1)
      (qsiPatchGaussianData_cp mu t (qsiDiffusionMatrix a b c)
        (qsiDiffusionMatrix_isSymm a b c) ht hCP)
  intro s hs t _ht hst
  have hz : (qsiXMatrix mu s * qsiNoise mu (t-s) (qsiDiffusionMatrix a b c) *
      (qsiXMatrix mu s).transpose).PosSemidef := by
    simpa only [Mat2.transpose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (hy (t-s) (sub_nonneg.mpr hst)).mul_mul_conjTranspose_same (qsiXMatrix mu s)
  have heq := qsiNoise_semigroup mu (t-s) s (qsiDiffusionMatrix a b c)
  rw [sub_add_cancel] at heq
  change Matrix.det (qsiNoise mu s (qsiDiffusionMatrix a b c)) ≤
    Matrix.det (qsiNoise mu t (qsiDiffusionMatrix a b c))
  rw [heq]
  exact real_fin2_det_add_mono (hy s hs) hz

/-- The actual Gaussian threshold witness is strictly decreasing, not merely
nonpositive on a grid or at the final time. -/
theorem qsiEBWitness_strictAntiOn {mu a b c : ℝ}
    (hCP : (qsiInfinitesimalCP (qsiDiffusionMatrix a b c)).PosSemidef) :
    StrictAntiOn (qsiEBWitness mu a b c) (Ici 0) := by
  intro s hs t ht hst
  have hd := qsiNoise_det_monotone (mu := mu) hCP hs ht hst.le
  have he : Real.exp (-3*t) < Real.exp (-3*s) := Real.exp_lt_exp.mpr (by linarith)
  have hp : 0 < (Real.exp (-3*s) - Real.exp (-3*t)) *
      (2 + Real.exp (-3*s) + Real.exp (-3*t)) :=
    mul_pos (sub_pos.mpr he) (by positivity)
  dsimp [qsiEBWitness]
  nlinarith

/-- Finite existence and unique onset for the actual QSI Gaussian criterion. -/
theorem qsi_gaussian_threshold_unique {mu a b c : ℝ} (hmu : 0 < mu) (hl : mu < 3/2)
    (hCP : (qsiInfinitesimalCP (qsiDiffusionMatrix a b c)).PosSemidef) :
    ∃! N : ℝ, 0 < N ∧ qsiEBWitness mu a b c N = 0 := by
  obtain ⟨N,hN,hz⟩ := qsi_gaussian_threshold_crossing hmu hl hCP
  refine ⟨N,⟨hN,hz⟩,?_⟩
  intro t ht
  exact (qsiEBWitness_strictAntiOn (mu := mu) hCP).injOn ht.1.le hN.le (ht.2.trans hz.symm)

end Mukanov


/-! ## Exact Gaussian EB time set -/

namespace Mukanov
open Set
open scoped Matrix.Norms.L2Operator ComplexOrder

/-- The Gaussian threshold holds exactly at and after the unique crossing. -/
theorem qsi_gaussianEB_iff_after_zero {mu a b c T N : ℝ}
    (hCP : (qsiInfinitesimalCP (qsiDiffusionMatrix a b c)).PosSemidef)
    (hT : 0 < T) (hz : qsiEBWitness mu a b c T = 0) (hN : 0 ≤ N) :
    (qsiPatchGaussianData mu N (qsiDiffusionMatrix a b c)
      (qsiDiffusionMatrix_isSymm a b c)).GaussianEBScalar ↔ T ≤ N := by
  have hc := qsiPatchGaussianData_cp mu N (qsiDiffusionMatrix a b c)
    (qsiDiffusionMatrix_isSymm a b c) hN hCP
  rw [physical_gaussianEB_iff_witness_nonpos
    (⟨qsiPatchGaussianData mu N (qsiDiffusionMatrix a b c)
      (qsiDiffusionMatrix_isSymm a b c)⟩ : GaussianChannel1) hc, qsiEBWitness_eq]
  constructor
  · intro h
    by_contra hn
    have hv := qsiEBWitness_strictAntiOn (mu := mu) hCP hN hT.le (lt_of_not_ge hn)
    rw [hz] at hv
    exact (not_lt_of_ge h) hv
  · intro h
    rcases lt_or_eq_of_le h with hlt | heq
    · have hv := qsiEBWitness_strictAntiOn (mu := mu) hCP hT.le hN hlt
      rw [hz] at hv
      exact hv.le
    · rw [← heq, hz]

/-- Exact interval of Gaussian EB times and its infimum for actual QSI data. -/
theorem qsi_gaussianEB_times {mu a b c : ℝ} (hmu : 0 < mu) (hl : mu < 3/2)
    (hCP : (qsiInfinitesimalCP (qsiDiffusionMatrix a b c)).PosSemidef) :
    ∃ T > 0,
      {N : ℝ | 0 ≤ N ∧ (qsiPatchGaussianData mu N (qsiDiffusionMatrix a b c)
        (qsiDiffusionMatrix_isSymm a b c)).GaussianEBScalar} = Ici T ∧
      sInf {N : ℝ | 0 ≤ N ∧ (qsiPatchGaussianData mu N (qsiDiffusionMatrix a b c)
        (qsiDiffusionMatrix_isSymm a b c)).GaussianEBScalar} = T := by
  obtain ⟨T,hT,hz⟩ := qsi_gaussian_threshold_crossing hmu hl hCP
  have heq : {N : ℝ | 0 ≤ N ∧ (qsiPatchGaussianData mu N (qsiDiffusionMatrix a b c)
      (qsiDiffusionMatrix_isSymm a b c)).GaussianEBScalar} = Ici T := by
    ext N
    constructor
    · rintro ⟨hN,hEB⟩
      exact (qsi_gaussianEB_iff_after_zero hCP hT hz hN).mp hEB
    · intro hTN
      have hN : 0 ≤ N := hT.le.trans hTN
      exact ⟨hN,(qsi_gaussianEB_iff_after_zero hCP hT hz hN).mpr hTN⟩
  refine ⟨T,hT,heq,?_⟩
  rw [heq, csInf_Ici]

end Mukanov

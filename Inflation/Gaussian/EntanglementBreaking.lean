import Inflation.Gaussian.CompletePositivity

namespace Inflation

open scoped ComplexOrder
open OneModeGaussianData

/-- Determinant of the Gaussian entanglement-breaking matrix. -/
theorem plusDefect_det_formula (Φ : GaussianChannel1) :
    Matrix.det (plusSymplecticDefectMatrix Φ.toOneModeGaussianData) =
      ((Matrix.det Φ.Y -
        ((1 + Φ.toOneModeGaussianData.tau) / 2) ^ 2 : ℝ) : ℂ) := by
  unfold plusSymplecticDefectMatrix
  rw [gaussian_eb_defect_scalar]
  rw [Matrix.det_fin_two]
  have hs := Φ.y_symm.apply 0 1
  simp [complexify2, Mat2.omega, Mat2.smul, Matrix.det_fin_two] at hs ⊢
  rw [hs]
  ring_nf
  rw [Complex.I_sq]
  norm_num
  ring

/-- The Gaussian EB matrix is Hermitian for symmetric added noise. -/
theorem plusDefect_isHermitian (Φ : GaussianChannel1) :
    (plusSymplecticDefectMatrix Φ.toOneModeGaussianData).IsHermitian := by
  unfold plusSymplecticDefectMatrix
  rw [gaussian_eb_defect_scalar]
  rw [Matrix.IsHermitian.ext_iff]
  intro i j
  fin_cases i <;> fin_cases j
  · simp [complexify2, Mat2.omega, Mat2.smul]
  · have hs := Φ.y_symm.apply 0 1
    simp [complexify2, Mat2.omega, Mat2.smul, hs]
    ring
  · have hs := Φ.y_symm.apply 1 0
    simp [complexify2, Mat2.omega, Mat2.smul, hs]
    ring
  · simp [complexify2, Mat2.omega, Mat2.smul]

/-- Scalar PPT threshold associated with the matrix
`Y+i(Ω+XΩXᵀ)/2`.  It is deliberately distinct from the full Gaussian EB
threshold until complete positivity is also imposed. -/
def GaussianPPTScalar (Φ : OneModeGaussianData) : Prop :=
  |1 + Φ.tau| / 2 ≤ Φ.y

/-- PSD of the partially-transposed Schur matrix implies the scalar PPT
threshold. -/
theorem plusDefectPSD_implies_PPTScalar
    (Φ : GaussianChannel1)
    (hPPT : (plusSymplecticDefectMatrix Φ.toOneModeGaussianData).PosSemidef) :
    GaussianPPTScalar Φ.toOneModeGaussianData := by
  have hdetC : 0 ≤ Matrix.det (plusSymplecticDefectMatrix Φ.toOneModeGaussianData) :=
    hPPT.det_nonneg
  rw [plusDefect_det_formula Φ] at hdetC
  have hre : 0 ≤ Matrix.det Φ.Y -
      ((1 + Φ.toOneModeGaussianData.tau) / 2) ^ 2 :=
    Complex.zero_le_real.mp hdetC
  have hdetR :
      ((1 + Φ.toOneModeGaussianData.tau) / 2) ^ 2 ≤ Matrix.det Φ.Y :=
    sub_nonneg.mp hre
  unfold GaussianPPTScalar OneModeGaussianData.y
  have hYdet : 0 ≤ Matrix.det Φ.Y := by
    nlinarith [sq_nonneg ((1 + Φ.toOneModeGaussianData.tau) / 2)]
  apply (Real.le_sqrt (div_nonneg (abs_nonneg _) (by norm_num)) hYdet).2
  calc
    (|1 + Φ.toOneModeGaussianData.tau| / 2) ^ 2
        = ((1 + Φ.toOneModeGaussianData.tau) / 2) ^ 2 := by
            rw [div_pow, div_pow, sq_abs]
    _ ≤ Matrix.det Φ.Y := hdetR

/-- On the physical noise cone, the scalar PPT threshold implies PSD of the
partially-transposed Schur matrix. -/
theorem noisePSD_PPTScalar_implies_plusDefectPSD
    (Φ : GaussianChannel1)
    (hY : Φ.Y.PosSemidef)
    (hScalar : GaussianPPTScalar Φ.toOneModeGaussianData) :
    (plusSymplecticDefectMatrix Φ.toOneModeGaussianData).PosSemidef := by
  apply hermitian_fin2_posSemidef_of_trace_det_nonneg
      (plusSymplecticDefectMatrix Φ.toOneModeGaussianData) (plusDefect_isHermitian Φ)
  · have h0 := hY.diag_nonneg (i := (0 : Fin 2))
    have h1 := hY.diag_nonneg (i := (1 : Fin 2))
    have hsum : 0 ≤ Φ.Y 0 0 + Φ.Y 1 1 := add_nonneg h0 h1
    simpa [Matrix.trace, Fin.sum_univ_two, plusSymplecticDefectMatrix, complexify2, Mat2.omega] using hsum
  · rw [plusDefect_det_formula Φ]
    unfold GaussianPPTScalar OneModeGaussianData.y at hScalar
    have hsquare :
        (|1 + Φ.toOneModeGaussianData.tau| / 2) ^ 2 ≤ Matrix.det Φ.Y :=
      (Real.le_sqrt (div_nonneg (abs_nonneg _) (by norm_num))
        (Φ.toOneModeGaussianData.noiseDetNonneg hY)).mp hScalar
    have hsame :
        ((1 + Φ.toOneModeGaussianData.tau) / 2) ^ 2 =
          (|1 + Φ.toOneModeGaussianData.tau| / 2) ^ 2 := by
      rw [div_pow, div_pow, sq_abs]
    rw [hsame]
    have hre : 0 ≤ Matrix.det Φ.Y -
        (|1 + Φ.toOneModeGaussianData.tau| / 2) ^ 2 := sub_nonneg.mpr hsquare
    exact Complex.zero_le_real.mpr hre

/-- Matrix and scalar PPT criteria agree once `Y` is PSD. -/
theorem plusDefectPSD_iff_PPTScalar_of_noisePSD
    (Φ : GaussianChannel1) (hY : Φ.Y.PosSemidef) :
    (plusSymplecticDefectMatrix Φ.toOneModeGaussianData).PosSemidef ↔
      GaussianPPTScalar Φ.toOneModeGaussianData :=
  ⟨plusDefectPSD_implies_PPTScalar Φ,
    noisePSD_PPTScalar_implies_plusDefectPSD Φ hY⟩

/-- CP and PPT scalar thresholds together are exactly the one-mode Gaussian EB
threshold `y ≥ (1+|τ|)/2`. -/
theorem cp_and_ppt_iff_gaussianEB (Φ : OneModeGaussianData) :
    Φ.CPScalar ∧ GaussianPPTScalar Φ ↔ Φ.GaussianEBScalar := by
  constructor
  · rintro ⟨hCP, hPPT⟩
    rcases le_total 0 Φ.tau with hτ | hτ
    · unfold GaussianPPTScalar at hPPT
      unfold OneModeGaussianData.GaussianEBScalar
      have hsum : |1 + Φ.tau| = 1 + |Φ.tau| := by
        rw [abs_of_nonneg hτ, abs_of_nonneg (by linarith)]
      simpa [hsum] using hPPT
    · unfold OneModeGaussianData.CPScalar at hCP
      unfold OneModeGaussianData.GaussianEBScalar
      rw [← abs_one_sub_eq_one_add_abs_of_nonpos hτ]
      exact hCP
  · intro hEB
    unfold OneModeGaussianData.GaussianEBScalar at hEB
    constructor
    · unfold OneModeGaussianData.CPScalar
      have htri : |1 - Φ.tau| ≤ 1 + |Φ.tau| := abs_one_sub_le_one_add_abs _
      linarith
    · unfold GaussianPPTScalar
      have htri : |1 + Φ.tau| ≤ 1 + |Φ.tau| := abs_one_add_le_one_add_abs _
      linarith

/-- Criterion-level form of current Proposition 1 (`thm:phase_conjugating_eb`).
The all-reference-state semantic closure is kept separate from this scalar
Gaussian layer. -/
theorem phase_conjugating_cp_implies_gaussianEB
    (Φ : OneModeGaussianData)
    (hCP : Φ.CPScalar)
    (hτ : Φ.tau ≤ 0) :
    Φ.GaussianEBScalar := by
  unfold OneModeGaussianData.CPScalar at hCP
  unfold OneModeGaussianData.GaussianEBScalar
  rw [← abs_one_sub_eq_one_add_abs_of_nonpos hτ]
  exact hCP

/-- Matrix-physical version of the phase-conjugating scalar implication.  This
starts from the actual CP matrix condition; only the final all-reference
measurement-and-preparation semantics is established in Inflation.Bosonic.EntanglementBreaking. -/
theorem phase_conjugating_physical_implies_gaussianEB
    (Φ : GaussianChannel1)
    (hCP : Φ.Physical)
    (hτ : Φ.toOneModeGaussianData.tau ≤ 0) :
    Φ.toOneModeGaussianData.GaussianEBScalar :=
  phase_conjugating_cp_implies_gaussianEB Φ.toOneModeGaussianData
    (GaussianChannel1.physical_implies_CPScalar Φ hCP) hτ

/-- Paper dilation identity specialized to a pure environment: if
`y = ν |1-τ|` and `ν = 1/2`, then `y = |1-τ|/2`. -/
theorem pure_environment_saturates_cp
    {τ y ν : ℝ}
    (hy : y = ν * |1 - τ|)
    (hν : ν = (1 : ℝ) / 2) :
    y = |1 - τ| / 2 := by
  rw [hy, hν]
  ring

end Inflation

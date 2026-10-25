import Inflation.Gaussian.EntanglementBreaking
import Inflation.MukhanovSasaki.ChannelDictionary

namespace Inflation
open OneModeGaussianData
open scoped ComplexOrder

/-- Root-free witness. Its sign is a derived Gaussian criterion, not a
substitute definition for all-reference-state entanglement breaking. -/
def gaussianWitness (Phi : OneModeGaussianData) : ℝ :=
  (1 + Phi.tau) ^ 2 - 4 * Mat2.det Phi.Y

def cpPolynomialMargin (Phi : OneModeGaussianData) : ℝ :=
  4 * Mat2.det Phi.Y - (1 - Phi.tau) ^ 2

theorem witness_add_cpMargin (Phi : OneModeGaussianData) :
    gaussianWitness Phi + cpPolynomialMargin Phi = 4 * Phi.tau := by
  unfold gaussianWitness cpPolynomialMargin
  ring

lemma abs_half_le_sqrt_iff_polynomial {a d : ℝ} (hd : 0 ≤ d) :
    |a| / 2 ≤ Real.sqrt d ↔ a ^ 2 ≤ 4 * d := by
  rw [Real.le_sqrt (div_nonneg (abs_nonneg a) (by norm_num)) hd]
  rw [div_pow, sq_abs]
  constructor <;> intro h <;> nlinarith

theorem physical_iff_noisePSD_and_cpPolynomial (Phi : GaussianChannel1) :
    Phi.Physical ↔ Phi.Y.PosSemidef ∧ 0 ≤ cpPolynomialMargin Phi.toOneModeGaussianData := by
  rw [GaussianChannel1.physical_iff_noisePSD_and_CPScalar]
  constructor
  · rintro ⟨hY, hCP⟩
    refine ⟨hY, ?_⟩
    have hh := (abs_half_le_sqrt_iff_polynomial
      (Phi.toOneModeGaussianData.noiseDetNonneg hY)).mp hCP
    unfold cpPolynomialMargin
    linarith
  · rintro ⟨hY, hC⟩
    refine ⟨hY, ?_⟩
    apply (abs_half_le_sqrt_iff_polynomial
      (Phi.toOneModeGaussianData.noiseDetNonneg hY)).mpr
    unfold cpPolynomialMargin at hC
    linarith

theorem physical_cpPolynomial_nonneg (Phi : GaussianChannel1) (hCP : Phi.Physical) :
    0 ≤ cpPolynomialMargin Phi.toOneModeGaussianData :=
  ((physical_iff_noisePSD_and_cpPolynomial Phi).mp hCP).2

theorem pptScalar_iff_witness_nonpos (Phi : OneModeGaussianData)
    (hY : Phi.Y.PosSemidef) :
    GaussianPPTScalar Phi ↔ gaussianWitness Phi ≤ 0 := by
  unfold GaussianPPTScalar OneModeGaussianData.y
  rw [abs_half_le_sqrt_iff_polynomial (Phi.noiseDetNonneg hY)]
  unfold gaussianWitness
  exact sub_nonpos.symm

/-- CP is essential: on the physical cone, the plus-defect determinant
criterion is exactly the usual Gaussian EB threshold. -/
theorem physical_gaussianEB_iff_witness_nonpos
    (Phi : GaussianChannel1) (hCP : Phi.Physical) :
    Phi.toOneModeGaussianData.GaussianEBScalar ↔
      gaussianWitness Phi.toOneModeGaussianData ≤ 0 := by
  rw [← cp_and_ppt_iff_gaussianEB]
  rw [pptScalar_iff_witness_nonpos _
    (GaussianChannel1.physical_implies_noisePSD Phi hCP)]
  simp only [GaussianChannel1.physical_implies_CPScalar Phi hCP, true_and]

theorem physical_not_gaussianEB_iff_witness_pos
    (Phi : GaussianChannel1) (hCP : Phi.Physical) :
    (¬ Phi.toOneModeGaussianData.GaussianEBScalar) ↔
      0 < gaussianWitness Phi.toOneModeGaussianData := by
  rw [physical_gaussianEB_iff_witness_nonpos Phi hCP]
  exact not_le

theorem witness_nonpos_of_nonpos_response
    (Phi : GaussianChannel1) (hCP : Phi.Physical)
    (ht : Phi.toOneModeGaussianData.tau ≤ 0) :
    gaussianWitness Phi.toOneModeGaussianData ≤ 0 := by
  have hc := physical_cpPolynomial_nonneg Phi hCP
  have hid := witness_add_cpMargin Phi.toOneModeGaussianData
  linarith

/-- Retained environmental determinant is not replaced by the pure value. -/
noncomputable def oneEnvPolynomial (tau environmentDet : ℝ) : ℝ :=
  tau - (environmentDet - 1 / 4) * (1 - tau) ^ 2

theorem dilation_witness_eq_four_oneEnvPolynomial
    {A B sigmaE : Mat2} (hAB : TopLeftSymplecticIdentity A B)
    (hE : sigmaE.IsSymm) :
    gaussianWitness (msOneModeGaussianData A B sigmaE hE) =
      4 * oneEnvPolynomial (Matrix.det A) (Matrix.det sigmaE) := by
  change (1 + Matrix.det A) ^ 2 - 4 * Matrix.det (msChannelNoise B sigmaE) = _
  rw [msChannelNoise_det_from_symplectic hAB]
  unfold oneEnvPolynomial
  ring

theorem paperDilation_witness_eq_four_oneEnvPolynomial
    {S : Mat4} {sigmaE : Mat2} (hS : IsPaperSymplectic S)
    (hE : sigmaE.IsSymm) :
    gaussianWitness (msOneModeGaussianData (systemBlock S) (environmentBlock S) sigmaE hE) =
      4 * oneEnvPolynomial (Matrix.det (systemBlock S)) (Matrix.det sigmaE) :=
  dilation_witness_eq_four_oneEnvPolynomial (paperSymplectic_topLeft hS) hE

/-- Conditional rational certificate. The ODE must separately certify these
interval inclusions; no numerical enclosure is assumed to have been computed. -/
theorem oneEnvPolynomial_coarse_lower_bound {tau e : ℝ}
    (htlo : (3 : ℝ) / 10 ≤ tau) (hthi : tau ≤ (8 : ℝ) / 25)
    (_helo : (1 : ℝ) / 4 ≤ e) (hehi : e ≤ (251 : ℝ) / 1000) :
    (29951 : ℝ) / 100000 ≤ oneEnvPolynomial tau e := by
  have hq : (1 - tau) ^ 2 ≤ (49 : ℝ) / 100 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr htlo)
      (show 0 ≤ (17 : ℝ) / 10 - tau by linarith)]
  have hp : (e - 1 / 4) * (1 - tau) ^ 2 ≤
      ((1 : ℝ) / 1000) * (49 / 100) :=
    mul_le_mul (by linarith) hq (sq_nonneg _) (by norm_num)
  unfold oneEnvPolynomial
  linarith

theorem mixed_environment_polynomial_example :
    oneEnvPolynomial ((1 : ℝ) / 5) 1 = -(7 : ℝ) / 25 := by
  norm_num [oneEnvPolynomial]

theorem pure_environment_polynomial (tau : ℝ) :
    oneEnvPolynomial tau ((1 : ℝ) / 4) = tau := by
  simp [oneEnvPolynomial]

/-- A symplectic dilation and an admissible environment yield the actual CP
matrix condition for the corresponding channel data. -/
theorem msOneMode_physical {A B sigmaE : Mat2}
    (hAB : TopLeftSymplecticIdentity A B) (hE : sigmaE.IsSymm)
    (hQ : IsQuantumCovariance sigmaE) :
    (⟨msOneModeGaussianData A B sigmaE hE⟩ : GaussianChannel1).Physical := by
  exact ms_gaussian_cp_matrix_posSemidef hAB hQ

/-- Full symplecticity, uncertainty, and certified determinant enclosures imply
failure of the Gaussian EB threshold without a pure-environment assumption. -/
theorem paperDilation_coarse_not_gaussianEB
    {S : Mat4} {sigmaE : Mat2} (hS : IsPaperSymplectic S)
    (hE : sigmaE.IsSymm) (hQ : IsQuantumCovariance sigmaE)
    (htlo : (3 : ℝ) / 10 ≤ Matrix.det (systemBlock S))
    (hthi : Matrix.det (systemBlock S) ≤ (8 : ℝ) / 25)
    (helo : (1 : ℝ) / 4 ≤ Matrix.det sigmaE)
    (hehi : Matrix.det sigmaE ≤ (251 : ℝ) / 1000) :
    ¬ (msOneModeGaussianData (systemBlock S) (environmentBlock S) sigmaE hE).GaussianEBScalar := by
  let Phi : GaussianChannel1 :=
    ⟨msOneModeGaussianData (systemBlock S) (environmentBlock S) sigmaE hE⟩
  apply (physical_not_gaussianEB_iff_witness_pos Phi
    (msOneMode_physical (paperSymplectic_topLeft hS) hE hQ)).mpr
  change 0 < gaussianWitness
    (msOneModeGaussianData (systemBlock S) (environmentBlock S) sigmaE hE)
  rw [paperDilation_witness_eq_four_oneEnvPolynomial hS hE]
  have hb := oneEnvPolynomial_coarse_lower_bound htlo hthi helo hehi
  linarith

end Inflation

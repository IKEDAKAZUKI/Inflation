import Inflation.Gaussian.PolynomialWitness
import Inflation.Gaussian.TMSV
import Mathlib.LinearAlgebra.Matrix.SchurComplement

namespace Inflation
open scoped ComplexOrder

/-- Local action of the channel on the system half of the actual TMSV
covariance. The reference input is unchanged. -/
noncomputable def tmsvOutputCovariance (Phi : OneModeGaussianData) (n : ℝ) : Mat4 :=
  fromBlocks Phi.X 0 0 1 * tmsvCovariance n *
    Matrix.transpose (fromBlocks Phi.X 0 0 1) + fromBlocks Phi.Y 0 0 0

def sumQuadraturePhase : Quad ⊕ Quad → Phase :=
  Sum.elim (fun i => (0, i)) (fun i => (1, i))

/-- The full partially transposed output uncertainty matrix, evaluated from
channel action, not defined by a scalar threshold or its Schur complement. -/
noncomputable def tmsvOutputPTUncertainty (Phi : OneModeGaussianData) (n : ℝ) :
    Matrix (Quad ⊕ Quad) (Quad ⊕ Quad) ℂ := fun i j =>
  (partialTransposeReference (tmsvOutputCovariance Phi n)
    (sumQuadraturePhase i) (sumQuadraturePhase j) : ℂ) +
  (Complex.I / 2) * (omega4 (sumQuadraturePhase i) (sumQuadraturePhase j) : ℂ)

theorem tmsvOutputPTUncertainty_blocks (Phi : OneModeGaussianData) (n : ℝ) :
    tmsvOutputPTUncertainty Phi n =
      Matrix.fromBlocks (tmsvPPTSystemBlock Phi n) (tmsvPPTCrossBlock Phi n)
        (tmsvPPTCrossBlock Phi n).conjTranspose (tmsvReferenceBlock n) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    fin_cases i <;> fin_cases j <;>
    simp [tmsvOutputPTUncertainty, sumQuadraturePhase, partialTransposeReference,
      referencePTSign, tmsvOutputCovariance, tmsvCovariance, fromBlocks,
      tmsvPPTSystemBlock, tmsvPPTCrossBlock, tmsvReferenceBlock, complexify2,
      omega4, Mat2.omega, tmsvZ, Mat2.ofEntries, Mat2.transpose,
      Matrix.mul_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two] <;> ring

theorem tmsvReferenceBlock_det (n : ℝ) :
    Matrix.det (tmsvReferenceBlock n) = ((n * (n + 1) : ℝ) : ℂ) := by
  simp [tmsvReferenceBlock, complexify2, Mat2.omega, Matrix.det_fin_two, tmsvV]
  ring_nf
  rw [Complex.I_sq]
  norm_num <;> ring

theorem tmsvReferenceBlock_isHermitian (n : ℝ) :
    (tmsvReferenceBlock n).IsHermitian := by
  rw [Matrix.IsHermitian.ext_iff]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [tmsvReferenceBlock, complexify2, Mat2.omega] <;> ring

theorem tmsvReferenceBlock_posDef {n : ℝ} (hn : 0 < n) :
    (tmsvReferenceBlock n).PosDef := by
  have hH := tmsvReferenceBlock_isHermitian n
  have hP : (tmsvReferenceBlock n).PosSemidef := by
    apply hermitian_fin2_posSemidef_of_trace_det_nonneg _ hH
    · simp [tmsvReferenceBlock, complexify2, Mat2.omega, Matrix.trace,
        Fin.sum_univ_two, tmsvV]
      linarith
    · rw [tmsvReferenceBlock_det]
      exact Complex.zero_le_real.mpr (mul_nonneg hn.le (by linarith))
  apply (hP.posDef_iff_det_ne_zero).2
  rw [tmsvReferenceBlock_det]
  have hpos : 0 < n * (n + 1) := mul_pos hn (by linarith)
  exact_mod_cast (ne_of_gt hpos)

/-- Exact full-output determinant identity. Neither `X` nor `Y` needs to be
invertible; the only inverse is the positive-energy reference block. -/
theorem tmsvOutputPTUncertainty_det (Phi : OneModeGaussianData)
    {n : ℝ} (hn : 0 < n) :
    Matrix.det (tmsvOutputPTUncertainty Phi n) =
      ((-(n * (n + 1) / 4) * gaussianWitness Phi : ℝ) : ℂ) := by
  letI : Invertible (tmsvReferenceBlock n) :=
    invertibleOfLeftInverse _ _ (tmsv_reference_inverse_left hn)
  rw [tmsvOutputPTUncertainty_blocks, Matrix.det_fromBlocks₂₂,
    Matrix.invOf_eq_nonsing_inv]
  change Matrix.det (tmsvReferenceBlock n) * Matrix.det (tmsvPPTSchur Phi n) = _
  rw [tmsv_ppt_schur_eq_plusDefectMatrix Phi hn,
    plusDefect_det_formula (⟨Phi⟩ : GaussianChannel1), tmsvReferenceBlock_det]
  simp only [gaussianWitness, Mat2.det]
  push_cast
  ring

/-- Positive root-free witness certifies an NPT output matrix. -/
theorem tmsvOutputPTUncertainty_not_psd_of_witness_pos
    (Phi : OneModeGaussianData) {n : ℝ} (hn : 0 < n)
    (hW : 0 < gaussianWitness Phi) :
    ¬ (tmsvOutputPTUncertainty Phi n).PosSemidef := by
  intro hP
  have hd := hP.det_nonneg
  rw [tmsvOutputPTUncertainty_det Phi hn] at hd
  have hr := Complex.zero_le_real.mp hd
  have hp : 0 < n * (n + 1) / 4 := by positivity
  nlinarith

/-- Full output PPT is reduced using a positive reference block, never by
mistaking nonnegative 4x4 determinant for positive semidefiniteness. -/
theorem tmsvOutputPTUncertainty_psd_iff_gaussianEB
    (Phi : GaussianChannel1) (hCP : Phi.Physical) {n : ℝ} (hn : 0 < n) :
    (tmsvOutputPTUncertainty Phi.toOneModeGaussianData n).PosSemidef ↔
      Phi.toOneModeGaussianData.GaussianEBScalar := by
  letI : Invertible (tmsvReferenceBlock n) :=
    invertibleOfLeftInverse _ _ (tmsv_reference_inverse_left hn)
  rw [tmsvOutputPTUncertainty_blocks,
    Matrix.PosDef.fromBlocks₂₂ _ _ (tmsvReferenceBlock_posDef hn)]
  exact finite_energy_tmsv_schur_psd_iff_gaussianEB Phi hCP hn

theorem tmsvOutputPTUncertainty_psd_iff_witness_nonpos
    (Phi : GaussianChannel1) (hCP : Phi.Physical) {n : ℝ} (hn : 0 < n) :
    (tmsvOutputPTUncertainty Phi.toOneModeGaussianData n).PosSemidef ↔
      gaussianWitness Phi.toOneModeGaussianData ≤ 0 :=
  (tmsvOutputPTUncertainty_psd_iff_gaussianEB Phi hCP hn).trans
    (physical_gaussianEB_iff_witness_nonpos Phi hCP)

end Inflation

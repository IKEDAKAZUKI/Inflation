import Inflation.Bosonic.PartialTransposeCovariance
import Inflation.Gaussian.TMSVOutput

/-! Actual positive partial transpose implies the manuscript matrix threshold.
The covariance identification is an explicit hypothesis for GENERAL X,Y.
No Gaussian channel realization or converse separability is assumed proved. -/
noncomputable section
namespace Inflation
open Bosonic
open scoped ComplexOrder

lemma actual_pt_uncertainty_eq_source (Phi : OneModeGaussianData) (n : ℝ) :
    (fockUncertaintyMatrix (referencePTCovariance (tmsvOutputCovariance Phi n))).submatrix
      sumQuadraturePhase sumQuadraturePhase=tmsvOutputPTUncertainty Phi n := by
  ext i j
  simp only [Matrix.submatrix_apply,fockUncertaintyMatrix,referencePTCovariance,
    referenceMomentumSign,tmsvOutputPTUncertainty,partialTransposeReference,referencePTSign]
  ring

/-- Necessary threshold for any actual finite-energy density with the literal
source covariance. The hypothesis identifies its moments, not Gaussianity. -/
theorem actual_positive_pt_implies_gaussian_threshold
    (rho : FockDensity (ℕ × ℕ)) (he : HasFiniteFockEnergy rho.operator)
    (Phi : GaussianChannel1) (hCP : Phi.Physical) {n : ℝ} (hn : 0<n)
    {d : Phase → ℝ} (hV : HasFockCovariance rho.operator d (tmsvOutputCovariance Phi.toOneModeGaussianData n))
    (T : FockOperator (ℕ × ℕ)) (hPT : HasReferencePartialTranspose rho.operator T)
    (hp : 0≤T) : Phi.toOneModeGaussianData.GaussianEBScalar := by
  have h := positive_pt_quantum_uncertainty rho he T hPT hp hV
  have hs := h.submatrix sumQuadraturePhase
  rw [actual_pt_uncertainty_eq_source] at hs
  exact (tmsvOutputPTUncertainty_psd_iff_gaussianEB Phi hCP hn).mp hs

/-- Root-free matrix violation now excludes positive actual bounded PT.
Only n is strictly positive; no inverse or rank restriction on X is used. -/
theorem actual_existing_pt_npt_of_witness
    (rho : FockDensity (ℕ × ℕ)) (he : HasFiniteFockEnergy rho.operator)
    (Phi : OneModeGaussianData) {n : ℝ} (hn : 0<n)
    {d : Phase → ℝ} (hV : HasFockCovariance rho.operator d (tmsvOutputCovariance Phi n))
    (T : FockOperator (ℕ × ℕ)) (hPT : HasReferencePartialTranspose rho.operator T)
    (hw : 0<gaussianWitness Phi) : ¬0≤T := by
  intro hp
  have hs := (positive_pt_quantum_uncertainty rho he T hPT hp hV).submatrix sumQuadraturePhase
  rw [actual_pt_uncertainty_eq_source] at hs
  exact tmsvOutputPTUncertainty_not_psd_of_witness_pos Phi hn hw hs

end Inflation

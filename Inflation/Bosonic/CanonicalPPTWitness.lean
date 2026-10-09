import Inflation.Bosonic.CanonicalPartialTranspose
import Inflation.Bosonic.ActualPPTCriterion

/-! Actual mixed-state witnesses without an externally supplied PT operator.
General X,Y still require identification of the same density's covariance;
this module does not claim a construction of general Gaussian channels. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Inflation
open Bosonic
open scoped ComplexOrder

/-- A violated uncertainty matrix certifies nonseparability of the same
actual finite-energy density. No existing PT is an input hypothesis. -/
theorem actual_not_separable_of_pt_uncertainty_violation
    (rho : FockDensity (ℕ × ℕ)) (he : HasFiniteFockEnergy rho.operator)
    {d : Phase → ℝ} {V : Matrix Phase Phase ℝ}
    (hV : HasFockCovariance rho.operator d V)
    (hbad : ¬Matrix.PosSemidef (fockUncertaintyMatrix (referencePTCovariance V))) :
    ¬FockTraceClass.IsSeparable (FockTraceClass.ofDensity rho) := by
  intro hs
  exact hbad (positive_pt_quantum_uncertainty rho he
    (canonicalReferencePT (FockTraceClass.ofDensity rho))
    (canonical_reference_pt_correct (FockTraceClass.ofDensity rho))
    (separable_canonical_reference_pt_nonneg _ hs) hV)

/-- The root-free source witness detects actual entanglement, not merely
nonpositivity conditional on the existence of a PT operator. -/
theorem actual_not_separable_of_gaussian_witness
    (rho : FockDensity (ℕ × ℕ)) (he : HasFiniteFockEnergy rho.operator)
    (Phi : OneModeGaussianData) {n : ℝ} (hn : 0<n)
    {d : Phase → ℝ} (hV : HasFockCovariance rho.operator d (tmsvOutputCovariance Phi n))
    (hw : 0<gaussianWitness Phi) :
    ¬FockTraceClass.IsSeparable (FockTraceClass.ofDensity rho) := by
  intro hs
  exact actual_existing_pt_npt_of_witness rho he Phi hn hV
    (canonicalReferencePT (FockTraceClass.ofDensity rho))
    (canonical_reference_pt_correct (FockTraceClass.ofDensity rho)) hw
    (separable_canonical_reference_pt_nonneg _ hs)

/-- Closed separability gives the manuscript threshold without an external
PT argument. Covariance identification for general X,Y stays explicit. -/
theorem actual_separable_implies_gaussian_threshold
    (rho : FockDensity (ℕ × ℕ)) (he : HasFiniteFockEnergy rho.operator)
    (Phi : GaussianChannel1) (hCP : Phi.Physical) {n : ℝ} (hn : 0<n)
    {d : Phase → ℝ} (hV : HasFockCovariance rho.operator d (tmsvOutputCovariance Phi.toOneModeGaussianData n))
    (hs : FockTraceClass.IsSeparable (FockTraceClass.ofDensity rho)) :
    Phi.toOneModeGaussianData.GaussianEBScalar :=
  actual_positive_pt_implies_gaussian_threshold rho he Phi hCP hn hV
    (canonicalReferencePT (FockTraceClass.ofDensity rho))
    (canonical_reference_pt_correct (FockTraceClass.ofDensity rho))
    (separable_canonical_reference_pt_nonneg _ hs)

end Inflation

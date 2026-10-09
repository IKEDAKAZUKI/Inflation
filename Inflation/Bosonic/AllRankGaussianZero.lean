import Inflation.Bosonic.GaussianNoiseRegularization
import Inflation.Bosonic.EntanglementBreaking
import Inflation.Bosonic.ChannelSourceWitness

/-! Exact finite-source entanglement-breaking characterization on every rank.
The singular-noise necessity proof postprocesses the same actual output PT
by constructed noise channels and takes only a scalar determinant limit. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open FockTraceClass
open scoped ComplexOrder

/-- A positive actual source PT forces the Gaussian EB threshold at every
positive response, including singular original noise. No original-output
moment, domain, separability, or implementation premise is supplied. -/
theorem positive_response_actual_pt_threshold (C : FockChannel ℕ ℕ) (Phi : GaussianChannel1)
    (hC : ActualGaussianWeylLaw C Phi.X Phi.Y) (hCP : Phi.Physical)
    (ht : 0 < Matrix.det Phi.X) (n : ℝ) (hn : 0 < n)
    (hp : 0 ≤ (C.sourceTMSVOutputPT n hn).val) : Phi.toOneModeGaussianData.GaussianEBScalar := by
  apply gaussian_threshold_of_regularizations Phi.X Phi.Y
  intro eps he
  let D := isotropicNoiseChannel eps he.le
  let P := inflatedGaussianData Phi eps
  have hreg : ActualGaussianWeylLaw (D.comp C) P.X P.Y :=
    actual_gaussian_noise_postprocessing C Phi hC eps he.le
  have hphys : P.Physical := inflated_gaussian_physical Phi hCP eps he.le
  have hdet : 0 < Matrix.det P.Y := inflated_noise_det_positive Phi.Y
    (GaussianChannel1.physical_implies_noisePSD Phi hCP) eps he
  have hm : HasJointMomentLaw (D.comp C) P.X P.Y :=
    actual_regular_gaussian_moment_law (D.comp C) P hreg hphys ht hdet
  have hpos : 0 ≤ ((D.comp C).sourceTMSVOutputPT n hn).val :=
    D.tensor_positive ℕ (C.sourceTMSVOutputPT n hn) hp
  exact channel_source_positive_pt_threshold (D.comp C) P hphys hm n hn hpos

/-- All ranks and both determinant signs in the original covariance convention. -/
theorem actual_gaussian_positive_pt_implies_threshold (C : FockChannel ℕ ℕ) (Phi : GaussianChannel1)
    (hC : ActualGaussianWeylLaw C Phi.X Phi.Y) (hCP : Phi.Physical)
    (n : ℝ) (hn : 0 < n) (hp : 0 ≤ (C.sourceTMSVOutputPT n hn).val) :
    Phi.toOneModeGaussianData.GaussianEBScalar := by
  by_cases ht : 0 < Matrix.det Phi.X
  · exact positive_response_actual_pt_threshold C Phi hC hCP ht n hn hp
  · have hs := GaussianChannel1.physical_implies_CPScalar Phi hCP
    change |1-Matrix.det Phi.X|/2 ≤ Real.sqrt (Matrix.det Phi.Y) at hs
    rw [abs_one_sub_eq_one_add_abs_of_nonpos (not_lt.mp ht)] at hs
    exact hs

/-- Operator-level EB is equivalent to the scalar threshold for the same
actual channel, with no rank condition and no covariance-only substitution. -/
theorem actual_gaussian_eb_iff_scalar (C : FockChannel ℕ ℕ) (Phi : GaussianChannel1)
    (hC : ActualGaussianWeylLaw C Phi.X Phi.Y) (hCP : Phi.Physical) :
    C.IsEntanglementBreaking ↔ Phi.toOneModeGaussianData.GaussianEBScalar := by
  constructor
  · intro heb
    have hz := C.eb_source_tmsv_log_zero heb 1 (by norm_num)
    have hp := (C.source_tmsv_output_log_zero_iff 1 (by norm_num)).2.mp hz
    rw [C.source_tmsv_output_canonical_pt 1 (by norm_num)] at hp
    exact actual_gaussian_positive_pt_implies_threshold C Phi hC hCP 1 (by norm_num) hp
  · exact actual_gaussian_eb_of_threshold C Phi.X Phi.Y hC
      (GaussianChannel1.physical_implies_noisePSD Phi hCP)

/-- Every fixed finite n>0 has exactly the same zero set as actual EB.
The quantity is the trace norm of the original channel's actual source PT. -/
theorem actual_gaussian_source_log_zero_iff_eb (C : FockChannel ℕ ℕ) (Phi : GaussianChannel1)
    (hC : ActualGaussianWeylLaw C Phi.X Phi.Y) (hCP : Phi.Physical)
    (n : ℝ) (hn : 0 < n) :
    Real.log ‖C.sourceTMSVOutputPT n hn‖=0 ↔ C.IsEntanglementBreaking := by
  constructor
  · intro hz
    have hp := (C.source_tmsv_output_log_zero_iff n hn).2.mp hz
    rw [C.source_tmsv_output_canonical_pt n hn] at hp
    apply (actual_gaussian_eb_iff_scalar C Phi hC hCP).mpr
    exact actual_gaussian_positive_pt_implies_threshold C Phi hC hCP n hn hp
  · exact fun heb => C.eb_source_tmsv_log_zero heb n hn

/-- The same original output is positive under partial transpose exactly at EB. -/
theorem actual_gaussian_source_pt_positive_iff_eb (C : FockChannel ℕ ℕ) (Phi : GaussianChannel1)
    (hC : ActualGaussianWeylLaw C Phi.X Phi.Y) (hCP : Phi.Physical)
    (n : ℝ) (hn : 0 < n) :
    0 ≤ (C.sourceTMSVOutputPT n hn).val ↔ C.IsEntanglementBreaking := by
  constructor
  · intro hp
    exact (actual_gaussian_eb_iff_scalar C Phi hC hCP).mpr
      (actual_gaussian_positive_pt_implies_threshold C Phi hC hCP n hn hp)
  · intro heb
    have hp := (C.source_tmsv_output_log_zero_iff n hn).2.mp (C.eb_source_tmsv_log_zero heb n hn)
    rwa [C.source_tmsv_output_canonical_pt n hn] at hp

/-- Strictly positive actual logarithmic PT norm detects exactly non-EB,
without an asserted positive lower margin near n=0 or the EB boundary. -/
theorem actual_gaussian_source_log_positive_iff_not_eb (C : FockChannel ℕ ℕ) (Phi : GaussianChannel1)
    (hC : ActualGaussianWeylLaw C Phi.X Phi.Y) (hCP : Phi.Physical)
    (n : ℝ) (hn : 0 < n) :
    0 < Real.log ‖C.sourceTMSVOutputPT n hn‖ ↔ ¬ C.IsEntanglementBreaking := by
  have h0 := (C.source_tmsv_output_log_zero_iff n hn).1
  have he := actual_gaussian_source_log_zero_iff_eb C Phi hC hCP n hn
  constructor
  · intro hp heb
    rw [he.mpr heb] at hp
    exact lt_irrefl 0 hp
  · intro hne
    apply lt_of_le_of_ne h0
    intro hz
    exact hne (he.mp hz.symm)

end Inflation.Bosonic

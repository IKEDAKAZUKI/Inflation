import Inflation.Bosonic.RankOneGaussian
import Inflation.Gaussian.EntanglementBreaking

/-! Entanglement breaking for every nonpositive response determinant.
Channel constructions cover the nonzero rank-one boundary, the rank-zero reset
and negative determinants for arbitrary reference states. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open FockTraceClass

/-- All-rank Gaussian EB sufficiency with the original response and noise. -/
theorem actual_gaussian_eb_of_threshold (C : FockChannel ℕ ℕ) (X Y : Mat2)
    (hC : ActualGaussianWeylLaw C X Y) (hY : Y.PosSemidef)
    (hy : (1+|Matrix.det X|)/2 ≤ Real.sqrt (Matrix.det Y)) : C.IsEntanglementBreaking := by
  by_cases hd : Matrix.det X=0
  · have hs : 1/2 ≤ Real.sqrt (Matrix.det Y) := by simpa only [hd,abs_zero,add_zero] using hy
    by_cases hx : X=0
    · subst X
      exact actual_zero_gaussian_eb C Y hC hY hs
    · exact actual_rank_one_gaussian_eb C X Y hC hd hx hY hs
  · exact actual_gaussian_eb_of_invertible_threshold C X Y hC hY hd hy

/-- The manuscript's actual-channel conclusion includes every tau=0 stratum. -/
theorem actual_phase_conjugating_eb (C : FockChannel ℕ ℕ) (data : GaussianChannel1)
    (hC : ActualGaussianWeylLaw C data.X data.Y) (hCP : data.Physical)
    (ht : Matrix.det data.X ≤ 0) : C.IsEntanglementBreaking := by
  apply actual_gaussian_eb_of_threshold C data.X data.Y hC (data.physical_implies_noisePSD hCP)
  have hs := data.physical_implies_CPScalar hCP
  change |1-Matrix.det data.X|/2 ≤ Real.sqrt (Matrix.det data.Y) at hs
  rw [abs_one_sub_eq_one_add_abs_of_nonpos ht] at hs
  exact hs

/-- A nonpositive response determinant gives a separable output for every reference state. -/
theorem original_nonpositive_response_all_reference_separable (C : FockChannel ℕ ℕ)
    (data : GaussianChannel1) (hC : ActualGaussianWeylLaw C data.X data.Y)
    (hCP : data.Physical) (ht : Matrix.det data.X ≤ 0)
    (κ : Type) (T : FockTraceClass (ℕ × κ)) (hT : IsDensity T) :
    IsSeparable (C.tensor κ T) := actual_phase_conjugating_eb C data hC hCP ht κ T hT

/-- The same actual finite-energy source output has zero logarithmic PT norm. -/
theorem nonpositive_response_source_log_zero (C : FockChannel ℕ ℕ) (data : GaussianChannel1)
    (hC : ActualGaussianWeylLaw C data.X data.Y) (hCP : data.Physical)
    (ht : Matrix.det data.X ≤ 0) (n : ℝ) (hn : 0 < n) :
    Real.log ‖C.sourceTMSVOutputPT n hn‖=0 :=
  C.eb_source_tmsv_log_zero (actual_phase_conjugating_eb C data hC hCP ht) n hn

end Inflation.Bosonic

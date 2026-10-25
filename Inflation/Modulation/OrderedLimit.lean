import Inflation.Modulation.PhysicalPreparation
import Inflation.Modulation.CoulombRows
import Inflation.Modulation.ConnectionData

/-! Assembly of the ordered modulation limit from connection data. Compact
preparation rotations cancel in the invariant of the same physical flow. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Modulation
open Features Filter Topology Set
open scoped Matrix.Norms.L2Operator

/-- Cancellation of the two right compact rotations for any observation row. -/
theorem compact_right_factors_cancel (d : UVKernelData) (S F : Mat4) (t : ℝ) :
    rowInvariant (observeRow (S*(d.rawFrame t*F)⁻¹))=rowInvariant (observeRow (S*F⁻¹)) := by
  rw [UVKernelData.rawFrame,Matrix.mul_inv_rev,Matrix.mul_inv_rev]
  change rowInvariant (observeRow (S*(F⁻¹*((bsRotation4 (d.theta t))⁻¹*
    (freeRotation4 (t-d.xStar))⁻¹))))=_
  rw [bsRotation4_inv,free_rotation_inverse]
  rw [← mul_assoc,← mul_assoc,rowInvariant_freeRotation,rowInvariant_beamSplitter]

/-- The invariant of the exact adjoint row L W(t)^(-1) has UV limit A(L). -/
theorem dual_row_invariant_limit (d : UVKernelData) (W : ℝ → Mat4) (L : Row4) (hL : L ≠ 0)
    (hW : ∀ x>0,IsPaperSymplectic (W x))
    (hnormal : Tendsto (fun t => (d.rawFrame t)⁻¹*W t) atTop (𝓝 (1 : Mat4))) :
    Tendsto (fun t => rowInvariant (dualRow L W t)) atTop (𝓝 (rowInvariant L)) := by
  let F := fun t => (d.rawFrame t)⁻¹*W t
  have hFsym : ∀ t>0,IsPaperSymplectic (F t) := fun t ht =>
    paperSymplectic_mul (paperSymplectic_inverse (uv_rawFrame_symplectic d t)) (hW t ht)
  have hF : ∀ t,W t=d.rawFrame t*F t := by
    intro t
    dsimp [F]
    rw [← mul_assoc,paperSymplectic_mul_inv (uv_rawFrame_symplectic d t),one_mul]
  have he (t : ℝ) : rowInvariant (dualRow L W t)=
      rowInvariant (observeRow (matrixFromRow L*(F t)⁻¹)) := by
    calc
      _ = rowInvariant (observeRow (matrixFromRow L*(d.rawFrame t*F t)⁻¹)) :=
        congrArg (fun A : Mat4 => rowInvariant (observeRow (matrixFromRow L*A⁻¹))) (hF t)
      _ = _ := compact_right_factors_cancel d (matrixFromRow L) (F t) t
  have hi := normalized_symplectic_inverse_tendsto hFsym hnormal
  have hp : Tendsto (fun t => matrixFromRow L*(F t)⁻¹) atTop (𝓝 (matrixFromRow L)) := by
    simpa only [mul_one] using tendsto_const_nhds.mul hi
  have hc : Continuous observeRow := by unfold observeRow; fun_prop
  have ho := (hc.tendsto (matrixFromRow L)).comp hp
  rw [observe_matrixFromRow] at ho
  have ha := (rowInvariant_continuousAt L hL).tendsto.comp ho
  simpa only [Function.comp_def,← he] using ha

/-- The ordered modulation limit determined by connection data. -/
theorem ordered_modulation_limit_of_connection (r m : ℝ) (hr : r ≠ 0)
    (W : ℝ → Mat4) (hW : NormalizedPhysicalFlow r m W)
    (evidence : ConnectionData r W) :
    (∀ ell>0,Tendsto (relativeResponse W ell) atTop (𝓝 (rowInvariant (observeRow (W ell))))) ∧
    Tendsto (fun ell => rowInvariant (observeRow (W ell))) (𝓝[>] (0 : ℝ))
      (𝓝 (sech (Real.pi*|r|/2))) := by
  let L := evidence.lateVector
  let c := evidence.endpointCoefficient
  let N := evidence.normalization
  have hcoef := connection_coefficients_nonzero c r evidence.endpoint_ne_zero hr
  have ha := coulomb_gram_limit (fun t => N • dualRow L W t)
    ‖connectionPlus c r‖ ‖connectionMinus c r‖
    (norm_pos_iff.mpr hcoef.2) (norm_nonneg _)
    evidence.mass_asymptotic evidence.determinant_asymptotic
  rw [connection_mass_factor_cancels c r evidence.endpoint_ne_zero hr] at ha
  have hdual : Tendsto (fun t => rowInvariant (dualRow L W t)) atTop (𝓝 (sech (Real.pi*|r|/2))) := by
    simpa only [rowInvariant_scale_all _ N evidence.normalization_ne_zero] using ha
  have hL := dual_row_invariant_limit (physicalUVData r m) W L evidence.lateVector_ne_zero hW.2.2.1 hW.2.2.2
  have hvalue : rowInvariant L=sech (Real.pi*|r|/2) := tendsto_nhds_unique hL hdual
  refine ⟨fun ell hell => physical_preparation_limit r m hW ell hell,?_⟩
  rw [← hvalue]
  exact late_invariant_limit W L evidence.lateVector_ne_zero hW.2.2.1 evidence.late_row

/-- The constant-turn modulation law with the ultraviolet limit taken first. -/
def AsymptoticModulationLaw : Prop :=
  ∀ (r m : ℝ),r ≠ 0 → 0 ≤ m →
    ∃ W : ℝ → Mat4,NormalizedPhysicalFlow r m W ∧
      (∀ ell>0,Tendsto (relativeResponse W ell) atTop (𝓝 (rowInvariant (observeRow (W ell))))) ∧
      Tendsto (fun ell => rowInvariant (observeRow (W ell))) (𝓝[>] (0 : ℝ))
        (𝓝 (sech (Real.pi*|r|/2)))

/-- A model-wide construction of connection data implies the modulation law. -/
theorem modulation_law_of_connection_construction
    (construct : ∀ (r m : ℝ),r ≠ 0 → 0 ≤ m →
      ∃ W : ℝ → Mat4,NormalizedPhysicalFlow r m W ∧ Nonempty (ConnectionData r W)) :
    AsymptoticModulationLaw := by
  intro r m hr hm
  obtain ⟨W,hW,⟨evidence⟩⟩ := construct r m hr hm
  obtain ⟨hi,ho⟩ := ordered_modulation_limit_of_connection r m hr W hW evidence
  exact ⟨W,hW,hi,ho⟩


end Inflation.Modulation

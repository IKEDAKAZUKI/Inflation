import Inflation.Modulation.PhysicalPreparation
import Inflation.Modulation.CoulombRows
import Inflation.Modulation.InvariantRegularity

/-! Exact ordered-limit closure of Appendix E. The Legendre/Fourier and late
projection evidence is an explicit premise. Its construction for the physical
model remains separately recorded, and is not an axiom of this library. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Modulation
open Features Filter Topology Set
open scoped Matrix.Norms.L2Operator

def matrixFromRow (L : Row4) : Mat4 := fun i j => if i=q then L j else 0

def dualRow (L : Row4) (W : ℝ → Mat4) (t : ℝ) : Row4 :=
  observeRow (matrixFromRow L*(W t)⁻¹)

theorem observe_matrixFromRow (L : Row4) : observeRow (matrixFromRow L)=L := by
  funext j
  simp [observeRow,matrixFromRow]

theorem rowInvariant_scale_all (w : Row4) (c : ℝ) (hc : c ≠ 0) :
    rowInvariant (c • w)=rowInvariant w := by
  by_cases hw : w=0
  · simp [hw,rowInvariant,envelopeAmplitude,amplitudeRadicand,rowTotal,rowSq,rowDot,
      systemRow,environmentRow]
  · exact rowInvariant_scale w hw c hc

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
    (hnormal : Tendsto (fun t => (d.rawFrame t)⁻¹*W t) atTop (𝓝 (1:Mat4))) :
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

/-- Exact source obligations for the late functional and E23. Their inputs
refer to the same original W, rather than a replacement oscillating matrix. -/
structure AnalyticConnectionEvidence (r : ℝ) (W : ℝ → Mat4) where
  lateVector : Row4
  endpointCoefficient : ℂ
  normalization : ℝ
  lateVector_ne_zero : lateVector ≠ 0
  endpoint_ne_zero : endpointCoefficient ≠ 0
  normalization_ne_zero : normalization ≠ 0
  late_row : Tendsto (fun ell => ell • observeRow (W ell)) (𝓝[>] (0:ℝ)) (𝓝 lateVector)
  mass_asymptotic : Tendsto
    (fun t => rowMass (normalization • dualRow lateVector W t)) atTop
    (𝓝 (8*(‖connectionPlus endpointCoefficient r‖^2+‖connectionMinus endpointCoefficient r‖^2)))
  determinant_asymptotic : Tendsto
    (fun t => rowDet (normalization • dualRow lateVector W t)) atTop
    (𝓝 (4*(‖connectionPlus endpointCoefficient r‖^2-‖connectionMinus endpointCoefficient r‖^2)))

/-- Conditional completion: all remaining source analytics are explicit in
`evidence`. This theorem does not assert that this evidence has been constructed. -/
theorem theorem2_from_analytic_connection (r m : ℝ) (hr : r ≠ 0)
    (W : ℝ → Mat4) (hW : NormalizedPhysicalFlow r m W)
    (evidence : AnalyticConnectionEvidence r W) :
    (∀ ell>0,Tendsto (relativeResponse W ell) atTop (𝓝 (rowInvariant (observeRow (W ell))))) ∧
    Tendsto (fun ell => rowInvariant (observeRow (W ell))) (𝓝[>] (0:ℝ))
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

/-- Full source target. It is a proposition to be discharged after constructing
the analytic evidence, and is deliberately separate from the conditional theorem. -/
def AsymptoticModulationTheorem2 : Prop :=
  ∀ (r m : ℝ),r ≠ 0 → 0 ≤ m →
    ∃ W : ℝ → Mat4,NormalizedPhysicalFlow r m W ∧
      (∀ ell>0,Tendsto (relativeResponse W ell) atTop (𝓝 (rowInvariant (observeRow (W ell))))) ∧
      Tendsto (fun ell => rowInvariant (observeRow (W ell))) (𝓝[>] (0:ℝ))
        (𝓝 (sech (Real.pi*|r|/2)))

/-- A construction of the remaining analytic evidence suffices to discharge
the complete manuscript target, with every model parameter explicitly quantified. -/
theorem theorem2_of_evidence_construction
    (construct : ∀ (r m : ℝ),r ≠ 0 → 0 ≤ m →
      ∃ W : ℝ → Mat4,NormalizedPhysicalFlow r m W ∧ Nonempty (AnalyticConnectionEvidence r W)) :
    AsymptoticModulationTheorem2 := by
  intro r m hr hm
  obtain ⟨W,hW,⟨evidence⟩⟩ := construct r m hr hm
  obtain ⟨hi,ho⟩ := theorem2_from_analytic_connection r m hr W hW evidence
  exact ⟨W,hW,hi,ho⟩

end Inflation.Modulation

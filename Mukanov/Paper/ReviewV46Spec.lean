import Mukanov.Bosonic.OriginalFiniteTurnBenchmarks

/-! Independently stated original physical conclusions. The closed root,
late-witness and purity propositions take no supplied numerical certificate,
residual bound, implementing unitary or substitute initial state. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mukanov.PaperSpecV46
open Mukanov.Bosonic Mukanov.Bosonic.FockTraceClass Set
open scoped Matrix.Norms.L2Operator

def OriginalCellCount : Prop :=
  originalCells.length=618

theorem originalCellCount_checked : OriginalCellCount :=
  @Mukanov.original_cells_count

def OriginalCellValidity : Prop :=
  ∀ c ∈ originalCells,c.Valid

theorem originalCellValidity_checked : OriginalCellValidity :=
  @Mukanov.original_cells_all_valid

def OriginalExactCellJoins : Prop :=
  AnchoredCellChain (-6) initialCellAnchor 6 originalCell0617.rightAnchor originalCells

theorem originalExactCellJoins_checked : OriginalExactCellJoins :=
  @Mukanov.original_cells_exact_chain

def OriginalClosedUniformODEError : Prop :=
  ∀ c ∈ originalCells,∀ N ∈ Icc (c.left:ℝ) (c.right:ℝ),
      ‖(c.approximation N)⁻¹*Bosonic.finiteTurnCertificateFrame originalFiniteTurn N-1‖ ≤
        cellTimeBudget (c.right:ℝ) ∧
      ‖Bosonic.finiteTurnCertificateFrame originalFiniteTurn N-c.approximation N‖ ≤
        (finiteCellPropagatorBound c:ℝ)*cellTimeBudget (c.right:ℝ)

theorem originalClosedUniformODEError_checked : OriginalClosedUniformODEError :=
  @Mukanov.original_cells_uniform_error

def OriginalCellResidualSoundness : Prop :=
  ∀ (c : FiniteTurnCellData) (hc : c.Valid) {N : ℝ}
    (hN : N ∈ Icc (c.left:ℝ) (c.right:ℝ)),
    ‖(c.approximation N)⁻¹*(deriv c.approximation N-
      Bosonic.finiteTurnNGenerator originalFiniteTurn N*c.approximation N)‖ ≤
        (cellResidualTolerance:ℝ)

theorem originalCellResidualSoundness_checked : OriginalCellResidualSoundness :=
  @Mukanov.finite_cell_original_residual_bound

def OriginalCellInverseSoundness : Prop :=
  ∀ (c : FiniteTurnCellData) (hc : c.Valid) {N : ℝ}
    (hN : N ∈ Icc (c.left:ℝ) (c.right:ℝ)),
    Matrix.det (c.approximation N) ≠ 0

theorem originalCellInverseSoundness_checked : OriginalCellInverseSoundness :=
  @Mukanov.finite_cell_invertible

def OriginalPreparationTimeSoundness : Prop :=
  ∀ (x : ℚ) (hx : 0<x) (T : DyadicInterval)
    (h : OriginalPreparationTimeCheck x T),
    T.Contains (finiteN originalFiniteTurn.epsilon (x:ℝ))

theorem originalPreparationTimeSoundness_checked : OriginalPreparationTimeSoundness :=
  @Mukanov.original_preparation_time_enclosure

def OriginalInitialFrame : Prop :=
  initialFrameInterval.Contains
    (finiteTurnCertificateFrame originalFiniteTurn (finiteN originalFiniteTurn.epsilon 250))

theorem originalInitialFrame_checked : OriginalInitialFrame :=
  @Mukanov.Bosonic.original_initial_frame_enclosure

def OriginalRetainedFrame : Prop :=
  replacementFrameInterval.Contains
    (finiteTurnCertificateFrame originalFiniteTurn (finiteN originalFiniteTurn.epsilon 20))

theorem originalRetainedFrame_checked : OriginalRetainedFrame :=
  @Mukanov.Bosonic.original_replacement_frame_enclosure

def OriginalFirstBracketSigns : Prop :=
  0<finiteTurnResponseDet originalFiniteTurn (originalRootOneLower:ℝ) ∧
    finiteTurnResponseDet originalFiniteTurn (originalRootOneUpper:ℝ)<0

theorem originalFirstBracketSigns_checked : OriginalFirstBracketSigns :=
  @Mukanov.Bosonic.original_root_one_endpoint_signs

def OriginalSecondBracketSigns : Prop :=
  finiteTurnResponseDet originalFiniteTurn (originalRootTwoLower:ℝ)<0 ∧
    0<finiteTurnResponseDet originalFiniteTurn (originalRootTwoUpper:ℝ)

theorem originalSecondBracketSigns_checked : OriginalSecondBracketSigns :=
  @Mukanov.Bosonic.original_root_two_endpoint_signs

def OriginalFirstBracketDerivative : Prop :=
  ∀ {N : ℝ}
    (hN : N ∈ Icc (originalRootOneLower:ℝ) (originalRootOneUpper:ℝ)),
    deriv (finiteTurnResponseDet originalFiniteTurn) N<0

theorem originalFirstBracketDerivative_checked : OriginalFirstBracketDerivative :=
  @Mukanov.Bosonic.original_root_one_derivative_negative

def OriginalSecondBracketDerivative : Prop :=
  ∀ {N : ℝ}
    (hN : N ∈ Icc (originalRootTwoLower:ℝ) (originalRootTwoUpper:ℝ)),
    0<deriv (finiteTurnResponseDet originalFiniteTurn) N

theorem originalSecondBracketDerivative_checked : OriginalSecondBracketDerivative :=
  @Mukanov.Bosonic.original_root_two_derivative_positive

def OriginalFirstBracketUniqueRoot : Prop :=
  ∃! N : ℝ,N ∈ Icc (originalRootOneLower:ℝ) (originalRootOneUpper:ℝ) ∧ finiteTurnResponseDet originalFiniteTurn N=0

theorem originalFirstBracketUniqueRoot_checked : OriginalFirstBracketUniqueRoot :=
  @Mukanov.Bosonic.original_root_one_bracket_unique

def OriginalSecondBracketUniqueRoot : Prop :=
  ∃! N : ℝ,N ∈ Icc (originalRootTwoLower:ℝ) (originalRootTwoUpper:ℝ) ∧ finiteTurnResponseDet originalFiniteTurn N=0

theorem originalSecondBracketUniqueRoot_checked : OriginalSecondBracketUniqueRoot :=
  @Mukanov.Bosonic.original_root_two_bracket_unique

def OriginalFinalResponse : Prop :=
  (3/10:ℝ) ≤ finiteTurnResponseDet originalFiniteTurn 6 ∧
      finiteTurnResponseDet originalFiniteTurn 6 ≤ 31/100

theorem originalFinalResponse_checked : OriginalFinalResponse :=
  @Mukanov.Bosonic.original_final_response_enclosure

def OriginalRetainedEnvironmentDeterminant : Prop :=
  Matrix.det (finiteTurnEnvironmentCovariance originalFiniteTurn) ≤ 9/25

theorem originalRetainedEnvironmentDeterminant_checked : OriginalRetainedEnvironmentDeterminant :=
  @Mukanov.Bosonic.original_retained_environment_determinant_bound

def OriginalFinalActualNonEB : Prop :=
  ¬ (finiteTurnReplacementChannel originalFiniteTurn (finiteTurnAtEfold originalFiniteTurn 6)).IsEntanglementBreaking

theorem originalFinalActualNonEB_checked : OriginalFinalActualNonEB :=
  @Mukanov.Bosonic.original_final_replacement_not_EB

def OriginalFiniteEnergyLateWitness : Prop :=
  0<Real.log ‖(finiteTurnReplacementChannel originalFiniteTurn
      (finiteTurnAtEfold originalFiniteTurn 6)).sourceTMSVOutputPT (1/5) (by norm_num)‖

theorem originalFiniteEnergyLateWitness_checked : OriginalFiniteEnergyLateWitness :=
  @Mukanov.Bosonic.original_late_negativity_positive

def OriginalFinalReferenceDeterminant : Prop :=
  (1564/1000:ℝ) ≤ finiteTurnCurvatureDeterminant originalFiniteTurn 6 ∧
      finiteTurnCurvatureDeterminant originalFiniteTurn 6 ≤ 1565/1000

theorem originalFinalReferenceDeterminant_checked : OriginalFinalReferenceDeterminant :=
  @Mukanov.Bosonic.original_final_curvature_determinant_enclosure

def OriginalActualPurityRounding : Prop :=
  (799/2000:ℝ)<finiteTurnOperatorPurity originalFiniteTurn 6 ∧
      finiteTurnOperatorPurity originalFiniteTurn 6<801/2000

theorem originalActualPurityRounding_checked : OriginalActualPurityRounding :=
  @Mukanov.Bosonic.original_final_operator_purity_enclosure

def OriginalEarlierActualEB : Prop :=
  (finiteTurnReplacementChannel originalFiniteTurn
      (finiteTurnAtEfold originalFiniteTurn (originalRootOneUpper:ℝ))).IsEntanglementBreaking

theorem originalEarlierActualEB_checked : OriginalEarlierActualEB :=
  @Mukanov.Bosonic.original_earlier_replacement_EB

def OriginalNoCPTPRecoveryMap : Prop :=
  ∀ (D : FockChannel ℕ ℕ),
    D.comp (finiteTurnReplacementChannel originalFiniteTurn
      (finiteTurnAtEfold originalFiniteTurn (originalRootOneUpper:ℝ))) ≠
      finiteTurnReplacementChannel originalFiniteTurn (finiteTurnAtEfold originalFiniteTurn 6)

theorem originalNoCPTPRecoveryMap_checked : OriginalNoCPTPRecoveryMap :=
  @Mukanov.Bosonic.original_recovery_has_no_CPTP_postprocessing

def OriginalRecoveryTimeOrdering : Prop :=
  finiteN originalFiniteTurn.epsilon 20 ≤ (originalRootOneUpper:ℝ) ∧
      (originalRootOneUpper:ℝ) ≤ 6

theorem originalRecoveryTimeOrdering_checked : OriginalRecoveryTimeOrdering :=
  @Mukanov.Bosonic.original_certified_recovery_chronology

def OriginalPhysicalCPIndivisibility : Prop :=
  ¬ FockChannel.IsCPDivisibleOn (Ici (finiteN originalFiniteTurn.epsilon 20))
      (fun N => finiteTurnReplacementChannel originalFiniteTurn (finiteTurnAtEfold originalFiniteTurn N))

theorem originalPhysicalCPIndivisibility_checked : OriginalPhysicalCPIndivisibility :=
  @Mukanov.Bosonic.original_finite_turn_not_CP_divisible

def OriginalFiniteEnergyLossRecovery : Prop :=
  Real.log ‖(finiteTurnReplacementChannel originalFiniteTurn
      (finiteTurnAtEfold originalFiniteTurn (originalRootOneUpper:ℝ))).sourceTMSVOutputPT (1/5) (by norm_num)‖=0 ∧
    0<Real.log ‖(finiteTurnReplacementChannel originalFiniteTurn
      (finiteTurnAtEfold originalFiniteTurn 6)).sourceTMSVOutputPT (1/5) (by norm_num)‖

theorem originalFiniteEnergyLossRecovery_checked : OriginalFiniteEnergyLossRecovery :=
  @Mukanov.Bosonic.original_finite_energy_loss_and_recovery

end Mukanov.PaperSpecV46

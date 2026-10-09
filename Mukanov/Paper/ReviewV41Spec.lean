import Mukanov.Bosonic.HamiltonianRegression
import Mukanov.Bosonic.HamiltonianExactClocks

/-! Independently stated original-source propositions for arbitrary positive
h_S, the original excitation budget, and the same actual output zero clock.
Output moments, implementing unitaries, and a diagonal h_S are not hypotheses. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder ENNReal
namespace Mukanov.PaperSpecV41
open Mukanov.Bosonic Mukanov.Bosonic.FockTraceClass

def OriginalPositiveHamiltonianCanonicalization : Prop :=
  ∀ (h : Mat2) (hh : h.PosDef),
    Matrix.det (inputHamiltonianPreparationMatrix h)=1 ∧
    (inputHamiltonianPreparationMatrix h).transpose*h*inputHamiltonianPreparationMatrix h =
      Real.sqrt (Matrix.det h) • (1 : Mat2)

theorem originalPositiveHamiltonianCanonicalization_checked : OriginalPositiveHamiltonianCanonicalization :=
  fun h hh => ⟨input_hamiltonian_preparation_det h hh,input_hamiltonian_canonical_congruence h hh⟩

def OriginalPositiveHamiltonianHilbertUnitary : Prop :=
  ∀ (h : Mat2) (hh : h.PosDef), ∃ U : FockSpace ℕ ≃ₗᵢ[ℂ] FockSpace ℕ,
    hamiltonianPreparation h hh = implementedOneChannel U ∧
    ∀ (xi : WeylSpace) (x : FockSpace ℕ),
      weyl xi (U x) = U (weyl (oneWeylPullback (inputHamiltonianPreparationMatrix h) xi) x)

theorem originalPositiveHamiltonianHilbertUnitary_checked : OriginalPositiveHamiltonianHilbertUnitary := by
  intro h hh
  exact ⟨symplecticOneUnitary _ (input_hamiltonian_preparation_det h hh),rfl,
    symplectic_one_implements _ (input_hamiltonian_preparation_det h hh)⟩

def OriginalPositiveHamiltonianFullInputLaw : Prop :=
  ∀ (h : Mat2) (hh : h.PosDef) (T : FockTraceClass ℕ) (xi : WeylSpace),
    fockTrace (((hamiltonianPreparation h hh).map T).val * weyl xi) =
      fockTrace (T.val * weyl (oneWeylPullback (inputHamiltonianPreparationMatrix h) xi))

theorem originalPositiveHamiltonianFullInputLaw_checked : OriginalPositiveHamiltonianFullInputLaw := by
  intro h hh T xi
  exact symplectic_one_channel_weyl _ (input_hamiltonian_preparation_det h hh) T xi

def OriginalPositiveHamiltonianReferenceInverse : Prop :=
  ∀ (h : Mat2) (hh : h.PosDef) (kappa : Type) (T : FockTraceClass (ℕ × kappa)),
    (hamiltonianPreparation h hh).tensor kappa ((hamiltonianNormalization h hh).tensor kappa T) = T ∧
    (hamiltonianNormalization h hh).tensor kappa ((hamiltonianPreparation h hh).tensor kappa T) = T

theorem originalPositiveHamiltonianReferenceInverse_checked : OriginalPositiveHamiltonianReferenceInverse := by
  intro h hh kappa T
  exact ⟨congrArg (fun C : FockChannel ℕ ℕ => C.tensor kappa T)
      (hamiltonian_preparation_normalization_inverse h hh),
    congrArg (fun C : FockChannel ℕ ℕ => C.tensor kappa T)
      (hamiltonian_normalization_preparation_inverse h hh)⟩

def OriginalMixedHamiltonianPreparationEnergy : Prop :=
  ∀ (h : Mat2) (hh : h.PosDef) (rho : FockDensity (ℕ × ℕ)) (he : HasFiniteFockEnergy rho.operator),
    ∃ hout : HasFiniteFockEnergy (channelOutputDensity (hamiltonianPreparation h hh) rho).operator,
      quadraticInputEnergy h (channelOutputDensity (hamiltonianPreparation h hh) rho) hout =
        Real.sqrt (Matrix.det h) * quadraticInputEnergy (1 : Mat2) rho he

theorem originalMixedHamiltonianPreparationEnergy_checked : OriginalMixedHamiltonianPreparationEnergy := by
  intro h hh rho he
  have hout := (hamiltonian_preparation_moment_law h hh rho he).1
  exact ⟨hout,hamiltonian_preparation_energy h hh rho he hout⟩

def OriginalHamiltonianQuadratureForm : Prop :=
  ∀ (h : Mat2) (rho : FockDensity (ℕ × ℕ)) (he : HasFiniteFockEnergy rho.operator),
    quadraticInputEnergy h rho he =
      (∑ i : Fin 2, ∑ j : Fin 2, h i j *
        (fockHSInner (quadratureOnSqrt rho.operator rho.positive he (0,i))
          (quadratureOnSqrt rho.operator rho.positive he (0,j))).re)/2

theorem originalHamiltonianQuadratureForm_checked : OriginalHamiltonianQuadratureForm :=
  quadratic_input_energy_as_form

def OriginalPositiveHamiltonianGroundOffset : Prop :=
  ∀ (h : Mat2) (hh : h.PosDef),
    (∀ (rho : FockDensity (ℕ × ℕ)) (he : HasFiniteFockEnergy rho.operator),
      Real.sqrt (Matrix.det h)/2 ≤ quadraticInputEnergy h rho he) ∧
    ∃ (rho : FockDensity (ℕ × ℕ)) (he : HasFiniteFockEnergy rho.operator),
      quadraticInputEnergy h rho he = Real.sqrt (Matrix.det h)/2

theorem originalPositiveHamiltonianGroundOffset_checked : OriginalPositiveHamiltonianGroundOffset :=
  original_positive_hamiltonian_ground

def OriginalPositiveHamiltonianPreparedMoments : Prop :=
  ∀ (h : Mat2) (hh : h.PosDef) (n : ℝ) (hn : 0 < n),
    HasFiniteFockEnergy (hamiltonianPreparedSource h hh n hn).operator ∧
      HasFockCovariance (hamiltonianPreparedSource h hh n hn).operator 0
        (channelMomentCovariance (inputHamiltonianPreparationMatrix h) 0 (tmsvCovariance n))

theorem originalPositiveHamiltonianPreparedMoments_checked : OriginalPositiveHamiltonianPreparedMoments :=
  hamiltonian_prepared_source_moments

def OriginalPositiveHamiltonianSourceExcitation : Prop :=
  ∀ (h : Mat2) (hh : h.PosDef) (n : ℝ) (hn : 0 < n),
    ∃ he : HasFiniteFockEnergy (hamiltonianPreparedSource h hh n hn).operator,
      quadraticInputEnergy h (hamiltonianPreparedSource h hh n hn) he - Real.sqrt (Matrix.det h)/2 =
        n*Real.sqrt (Matrix.det h)

theorem originalPositiveHamiltonianSourceExcitation_checked : OriginalPositiveHamiltonianSourceExcitation := by
  intro h hh n hn
  exact ⟨(hamiltonian_prepared_source_moments h hh n hn).1,hamiltonian_prepared_source_excitation h hh n hn _⟩

def OriginalPositiveHamiltonianLiteralBudget : Prop :=
  ∀ (h : Mat2) (hh : h.PosDef) (E : ℝ), 0 < E →
    ∃ (n : ℝ) (hn : 0 < n)
      (he : HasFiniteFockEnergy (hamiltonianPreparedSource h hh n hn).operator),
      n = E/Real.sqrt (Matrix.det h) ∧
      (∑ i : Fin 2, ∑ j : Fin 2, h i j *
        (fockHSInner
          (quadratureOnSqrt (hamiltonianPreparedSource h hh n hn).operator
            (hamiltonianPreparedSource h hh n hn).positive he (0,i))
          (quadratureOnSqrt (hamiltonianPreparedSource h hh n hn).operator
            (hamiltonianPreparedSource h hh n hn).positive he (0,j))).re)/2 -
        Real.sqrt (Matrix.det h)/2 = E

theorem originalPositiveHamiltonianLiteralBudget_checked : OriginalPositiveHamiltonianLiteralBudget := by
  intro h hh E hE
  obtain ⟨n,hn,he,hparam,henergy⟩ := hamiltonian_source_budget h hh E hE
  refine ⟨n,hn,he,hparam,?_⟩
  rw [← quadratic_input_energy_as_form]
  exact henergy

def OriginalHamiltonianPreparedSameOutput : Prop :=
  ∀ (C : FockChannel ℕ ℕ) (h : Mat2) (hh : h.PosDef) (n : ℝ) (hn : 0 < n),
    (hamiltonianInputChannel C h hh).sourceTMSVOutput n hn =
      C.tensor ℕ (ofDensity (hamiltonianPreparedSource h hh n hn))

theorem originalHamiltonianPreparedSameOutput_checked : OriginalHamiltonianPreparedSameOutput :=
  hamiltonian_input_same_output

def OriginalAllRankHamiltonianSameSourceZero : Prop :=
  ∀ (C : FockChannel ℕ ℕ) (Phi : GaussianChannel1),
    ActualGaussianWeylLaw C Phi.X Phi.Y → Phi.Physical →
    ∀ (h : Mat2) (hh : h.PosDef) (n : ℝ) (hn : 0 < n),
      Real.log ‖(hamiltonianInputChannel C h hh).sourceTMSVOutputPT n hn‖=0 ↔ C.IsEntanglementBreaking

theorem originalAllRankHamiltonianSameSourceZero_checked : OriginalAllRankHamiltonianSameSourceZero :=
  hamiltonian_source_log_zero_iff_eb

def OriginalAllRankHamiltonianSameSourcePositivePT : Prop :=
  ∀ (C : FockChannel ℕ ℕ) (Phi : GaussianChannel1),
    ActualGaussianWeylLaw C Phi.X Phi.Y → Phi.Physical →
    ∀ (h : Mat2) (hh : h.PosDef) (n : ℝ) (hn : 0 < n),
      0 ≤ ((hamiltonianInputChannel C h hh).sourceTMSVOutputPT n hn).val ↔ C.IsEntanglementBreaking

theorem originalAllRankHamiltonianSameSourcePositivePT_checked : OriginalAllRankHamiltonianSameSourcePositivePT :=
  hamiltonian_source_pt_positive_iff_eb

def OriginalAllRankHamiltonianBudgetWitness : Prop :=
  ∀ (C : FockChannel ℕ ℕ) (Phi : GaussianChannel1),
    ActualGaussianWeylLaw C Phi.X Phi.Y → Phi.Physical →
    ∀ (h : Mat2) (hh : h.PosDef) (E : ℝ), 0 < E → ¬ C.IsEntanglementBreaking →
      ∃ (n : ℝ) (hn : 0 < n)
        (he : HasFiniteFockEnergy (hamiltonianPreparedSource h hh n hn).operator),
        quadraticInputEnergy h (hamiltonianPreparedSource h hh n hn) he-Real.sqrt (Matrix.det h)/2 ≤ E ∧
        ¬ 0 ≤ ((hamiltonianInputChannel C h hh).sourceTMSVOutputPT n hn).val ∧
        0 < Real.log ‖(hamiltonianInputChannel C h hh).sourceTMSVOutputPT n hn‖

theorem originalAllRankHamiltonianBudgetWitness_checked : OriginalAllRankHamiltonianBudgetWitness :=
  original_positive_hamiltonian_budget_npt

def OriginalHamiltonianExactEventSets : Prop :=
  ∀ (C : ℝ → FockChannel ℕ ℕ) (Phi : ℝ → GaussianChannel1),
    (∀ t, 0 ≤ t → ActualGaussianWeylLaw (C t) (Phi t).X (Phi t).Y) →
    (∀ t, 0 ≤ t → (Phi t).Physical) →
    ∀ (h : Mat2) (hh : h.PosDef) (n : ℝ) (hn : 0 < n),
      {t : ℝ | 0 ≤ t ∧ Real.log ‖(hamiltonianInputChannel (C t) h hh).sourceTMSVOutputPT n hn‖=0} =
        {t : ℝ | 0 ≤ t ∧ (C t).IsEntanglementBreaking}

theorem originalHamiltonianExactEventSets_checked : OriginalHamiltonianExactEventSets :=
  hamiltonian_source_zero_event_sets

def OriginalHamiltonianExtendedClocks : Prop :=
  ∀ (C : ℝ → FockChannel ℕ ℕ) (Phi : ℝ → GaussianChannel1),
    (∀ t, 0 ≤ t → ActualGaussianWeylLaw (C t) (Phi t).X (Phi t).Y) →
    (∀ t, 0 ≤ t → (Phi t).Physical) →
    ∀ (h : Mat2) (hh : h.PosDef) (n : ℝ) (hn : 0 < n),
      physicalEventClock (fun t => Real.log ‖(hamiltonianInputChannel (C t) h hh).sourceTMSVOutputPT n hn‖=0) =
        physicalEventClock (fun t => (C t).IsEntanglementBreaking)

theorem originalHamiltonianExtendedClocks_checked : OriginalHamiltonianExtendedClocks :=
  hamiltonian_source_exact_zero_clock

def OriginalHamiltonianClockIndependence : Prop :=
  ∀ (C : ℝ → FockChannel ℕ ℕ) (Phi : ℝ → GaussianChannel1),
    (∀ t, 0 ≤ t → ActualGaussianWeylLaw (C t) (Phi t).X (Phi t).Y) →
    (∀ t, 0 ≤ t → (Phi t).Physical) →
    ∀ (h k : Mat2) (hh : h.PosDef) (hk : k.PosDef) (n m : ℝ) (hn : 0 < n) (hm : 0 < m),
      physicalEventClock (fun t => Real.log ‖(hamiltonianInputChannel (C t) h hh).sourceTMSVOutputPT n hn‖=0) =
        physicalEventClock (fun t => Real.log ‖(hamiltonianInputChannel (C t) k hk).sourceTMSVOutputPT m hm‖=0)

theorem originalHamiltonianClockIndependence_checked : OriginalHamiltonianClockIndependence :=
  hamiltonian_source_zero_clock_independent

def OriginalOffDiagonalHamiltonianRegression : Prop :=
  offDiagonalInputHamiltonian.PosDef ∧ offDiagonalInputHamiltonian 0 1=1 ∧
    inputHamiltonianFrequency offDiagonalInputHamiltonian=Real.sqrt 3 ∧
    ∃ (n : ℝ) (hn : 0 < n)
      (he : HasFiniteFockEnergy (hamiltonianPreparedSource offDiagonalInputHamiltonian
        off_diagonal_input_hamiltonian_positive n hn).operator),
      quadraticInputEnergy offDiagonalInputHamiltonian
        (hamiltonianPreparedSource offDiagonalInputHamiltonian off_diagonal_input_hamiltonian_positive n hn) he -
        Real.sqrt 3/2 ≤ 1 ∧
      ¬ 0 ≤ ((hamiltonianInputChannel (FockChannel.identity ℕ) offDiagonalInputHamiltonian
        off_diagonal_input_hamiltonian_positive).sourceTMSVOutputPT n hn).val ∧
      0 < Real.log ‖(hamiltonianInputChannel (FockChannel.identity ℕ) offDiagonalInputHamiltonian
        off_diagonal_input_hamiltonian_positive).sourceTMSVOutputPT n hn‖

theorem originalOffDiagonalHamiltonianRegression_checked : OriginalOffDiagonalHamiltonianRegression :=
  ⟨off_diagonal_input_hamiltonian_positive,off_diagonal_input_cross_term,
    off_diagonal_input_hamiltonian_frequency,off_diagonal_unit_budget_actual_npt⟩

end Mukanov.PaperSpecV41

import Mukanov.Bosonic.HankelImplementedChannel

/-! Independent original-source contracts for external review v28.
Final QSI statements take only original microscopic/input parameters. Their
unitaries, Weyl laws, semigroup, output factors and output moments are derived.
General Gaussian EB sufficiency and original MS implementers remain separate. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder
namespace Mukanov.PaperSpecV37
open Mukanov.Bosonic Mukanov.Bosonic.FockTraceClass

/-- Every original Fock vector, including the passive balanced implementation. -/
def OriginalBalancedPassive : Prop :=
  ∀ (a : JointQuadratureDirection) (x : FockSpace (ℕ × ℕ)),
    jointWeyl a (balancedMixUnitary x) =
      balancedMixUnitary (jointWeyl
        (jointWeylPullback (passiveMixMatrix balancedAmplitude balancedAmplitude) a) x)

theorem originalBalancedPassive_checked : OriginalBalancedPassive :=
  implements_joint_passive_mix _ _ balanced_amplitude_normalized

/-- A reducing vacuum subspace, inverse and genuine compressed Hilbert unitary. -/
def OriginalAncillaRestriction : Prop :=
  ∀ (U : JointFockUnitary),
    (∀ (a : ℂ) (x : FockSpace (ℕ × ℕ)),
      jointDisplacement 0 a (U x) = U (jointDisplacement 0 a x)) →
    ∃ V : FockSpace ℕ ≃ₗᵢ[ℂ] FockSpace ℕ, ∀ x : FockSpace ℕ,
      ancillaVacuumInsert (V x) = U (ancillaVacuumInsert x) ∧
      ancillaVacuumInsert (ancillaVacuumExtract (U.symm (ancillaVacuumInsert x))) =
        U.symm (ancillaVacuumInsert x)

theorem originalAncillaRestriction_checked : OriginalAncillaRestriction := by
  intro U hU
  refine ⟨ancillaRestrictedUnitary U hU,?_⟩
  intro x
  exact ⟨ancilla_restricted_intertwines U hU x,
    ancilla_vacuum_invariant U.symm (commutes_ancilla_inverse U hU) x⟩

/-- Strictly positive d includes 1 and values below 1, with an actual Fock unitary. -/
def OriginalPositiveDiagonal : Prop :=
  ∀ (d : ℝ) (hd : 0 < d) (xi : WeylSpace) (x : FockSpace ℕ),
    weyl xi (positiveDiagonalUnitary d hd x) =
      positiveDiagonalUnitary d hd (weyl
        (WithLp.toLp 2 (fun j => ∑ i, xi i*(Matrix.diagonal (fun k : Fin 2 => if k=0 then d else d⁻¹)) i j)) x)

theorem originalPositiveDiagonal_checked : OriginalPositiveDiagonal :=
  positive_diagonal_implements

/-- An implementer is constructed for every determinant-one real matrix. -/
def OriginalOneModeImplementer : Prop :=
  ∀ (M : Matrix (Fin 2) (Fin 2) ℝ), Matrix.det M=1 →
    ∃ U : FockSpace ℕ ≃ₗᵢ[ℂ] FockSpace ℕ,
      ∀ (xi : WeylSpace) (x : FockSpace ℕ),
        weyl xi (U x) = U (weyl (WithLp.toLp 2 (fun j => ∑ i, xi i*M i j)) x)

theorem originalOneModeImplementer_checked : OriginalOneModeImplementer :=
  exists_original_one_mode_implementer

/-- Original anisotropic source matrices and unrestricted complex trace-class inputs. -/
def OriginalQSIAllInputWeyl : Prop :=
  ∀ (mu N : ℝ) (D : Mat2) (hD : D.IsSymm) (hN : 0 ≤ N)
    (hCP : (qsiInfinitesimalCP D).PosSemidef) (T : FockTraceClass ℕ) (xi : WeylSpace),
    fockTrace (((qsiImplementedChannel mu N D hD hN hCP).map T).val * weyl xi) =
      Complex.exp ((-(∑ i, ∑ j, xi i * qsiNoise mu N D i j * xi j)/2 : ℝ):ℂ) *
        fockTrace (T.val * weyl (WithLp.toLp 2 (fun j => ∑ i, xi i*qsiXMatrix mu N i j)))

theorem originalQSIAllInputWeyl_checked : OriginalQSIAllInputWeyl :=
  qsi_implemented_weyl

/-- N=0 uses the actual identity without inverting the vanishing noise. -/
def OriginalQSIZeroTime : Prop :=
  ∀ (mu : ℝ) (D : Mat2) (hD : D.IsSymm) (hCP : (qsiInfinitesimalCP D).PosSemidef),
    qsiImplementedChannel mu 0 D hD (by norm_num) hCP = FockChannel.identity ℕ

theorem originalQSIZeroTime_checked : OriginalQSIZeroTime := qsi_implemented_zero

/-- Every reference index type and every joint trace-class input share the same semigroup. -/
def OriginalQSIReferenceSemigroup : Prop :=
  ∀ (mu N h : ℝ) (D : Mat2) (hD : D.IsSymm) (hN : 0 ≤ N) (hh : 0 ≤ h)
    (hCP : (qsiInfinitesimalCP D).PosSemidef) (kappa : Type) (T : FockTraceClass (ℕ × kappa)),
    (qsiImplementedChannel mu (N+h) D hD (add_nonneg hN hh) hCP).tensor kappa T =
      (qsiImplementedChannel mu h D hD hh hCP).tensor kappa
        ((qsiImplementedChannel mu N D hD hN hCP).tensor kappa T)

theorem originalQSIReferenceSemigroup_checked : OriginalQSIReferenceSemigroup :=
  qsi_implemented_reference_semigroup

/-- The original prepared dilation accepts genuinely mixed, noncentered SR inputs. -/
def OriginalMixedPreparedMoments : Prop :=
  ∀ (U : FockSpace (ℕ × ℕ) ≃ₗᵢ[ℂ] FockSpace (ℕ × ℕ))
    (S : (Fin 2 × Fin 2) → (Fin 2 × Fin 2) → ℝ),
    (∀ (a : JointQuadratureDirection) (x : FockSpace (ℕ × ℕ)),
      jointWeyl a (U x) = U (jointWeyl (jointWeylPullback S a) x)) →
    ∀ (rho : FockDensity (ℕ × ℕ)) (hrho : HasFiniteFockEnergy rho.operator)
      (sigma : FockDensity ℕ) (hsigma : HasFiniteOneModeEnergy sigma.operator),
    let out := (preparedDilation U (ofDensity sigma) ⟨sigma.positive,sigma.trace_one⟩).tensor ℕ (ofDensity rho)
    HasFiniteFockEnergy out.val ∧ HasFockCovariance out.val
      (mixedReducedMean S (densityQuadratureMean rho hrho) (oneModeMean sigma hsigma))
      (mixedReducedCovariance S (finiteEnergyCovariance rho hrho) (oneModeCovariance sigma hsigma))

theorem originalMixedPreparedMoments_checked : OriginalMixedPreparedMoments :=
  mixed_prepared_covariance_from_weyl

/-- Same anisotropic QSI output, with no Gaussian or pure-input restriction. -/
def OriginalQSIMixedInputMoments : Prop :=
  ∀ (mu N : ℝ) (D : Mat2) (hD : D.IsSymm) (hN : 0 ≤ N)
    (hCP : (qsiInfinitesimalCP D).PosSemidef)
    (rho : FockDensity (ℕ × ℕ)) (he : HasFiniteFockEnergy rho.operator),
    let out := (qsiImplementedChannel mu N D hD hN hCP).tensor ℕ (ofDensity rho)
    HasFiniteFockEnergy out.val ∧ HasFockCovariance out.val
      (channelMomentMean (qsiXMatrix mu N) (densityQuadratureMean rho he))
      (channelMomentCovariance (qsiXMatrix mu N) (qsiNoise mu N D) (finiteEnergyCovariance rho he))

theorem originalQSIMixedInputMoments_checked : OriginalQSIMixedInputMoments :=
  qsi_implemented_moment_law

/-- Both old he and hV premises are conclusions for the same original QSI source output. -/
def OriginalQSISourceMoments : Prop :=
  ∀ (mu N : ℝ) (D : Mat2) (hD : D.IsSymm) (hN : 0 ≤ N)
    (hCP : (qsiInfinitesimalCP D).PosSemidef) (n : ℝ) (hn : 0 < n),
    HasFiniteFockEnergy ((qsiImplementedChannel mu N D hD hN hCP).sourceTMSVOutput n hn).val ∧
      HasFockCovariance ((qsiImplementedChannel mu N D hD hN hCP).sourceTMSVOutput n hn).val
        0 (tmsvOutputCovariance (qsiPatchGaussianData mu N D hD) n)

theorem originalQSISourceMoments_checked : OriginalQSISourceMoments := qsi_original_source_moments

/-- The original number-basis energy series is summable to the actual covariance trace. -/
def OriginalQSISourceEnergy : Prop :=
  ∀ (mu N : ℝ) (D : Mat2) (hD : D.IsSymm) (hN : 0 ≤ N)
    (hCP : (qsiInfinitesimalCP D).PosSemidef) (n : ℝ) (hn : 0 < n),
    HasSum (fun p : ℕ × ℕ => ((p.1:ℝ)+(p.2:ℝ)+1) *
      fockDiagonal ((qsiImplementedChannel mu N D hD hN hCP).sourceTMSVOutput n hn).val p)
      ((∑ i : Fin 2 × Fin 2, tmsvOutputCovariance (qsiPatchGaussianData mu N D hD) n i i)/2)

theorem originalQSISourceEnergy_checked : OriginalQSISourceEnergy := qsi_original_source_energy

/-- Actual QSI log-PT monotonicity, on exactly the nonnegative physical time set. -/
def OriginalQSIPhysicalMonotonicity : Prop :=
  ∀ (mu : ℝ) (D : Mat2) (hD : D.IsSymm) (hCP : (qsiInfinitesimalCP D).PosSemidef)
    (n : ℝ) (hn : 0 < n),
    AntitoneOn (fun N => Real.log ‖(qsiPhysicalFamily mu D hD hCP N).sourceTMSVOutputPT n hn‖) (Set.Ici 0)

theorem originalQSIPhysicalMonotonicity_checked : OriginalQSIPhysicalMonotonicity :=
  qsi_implemented_tmsv_log_antitone

/-- Canonical Hankel amplitudes supply CP analytically for all original input operators. -/
def OriginalHankelAllInputWeyl : Prop :=
  ∀ (N : ℝ) (hN : 0 ≤ N) (T : FockTraceClass ℕ) (xi : WeylSpace),
    fockTrace (((qsiHankelImplemented N hN).map T).val * weyl xi) =
      Complex.exp ((-(∑ i, ∑ j, xi i *
        qsiNoise (1/5) N (qsiShellDiffusion qsiBenchmarkPhi qsiBenchmarkMomentum) i j * xi j)/2 : ℝ):ℂ) *
        fockTrace (T.val * weyl (WithLp.toLp 2 (fun j => ∑ i, xi i*qsiXMatrix (1/5) N i j)))

theorem originalHankelAllInputWeyl_checked : OriginalHankelAllInputWeyl := qsi_hankel_implemented_weyl

/-- The original benchmark has accurate stochastic laws and actual entanglement transmission. -/
def OriginalHankelAccuracyWithEntanglement : Prop :=
  let a := qsiShellQQ qsiBenchmarkPhi
  let b := qsiShellQP qsiBenchmarkPhi qsiBenchmarkMomentum
  let c := qsiShellPP qsiBenchmarkMomentum
  let V := qsiStationaryFieldVariance (1/5) a b c
  qsiTrueDiscrepancy (1/5) 1 a b c V (1/10) 15 ≤ (1/1000:ℝ) ∧
    qsiSourceAccuracyTime (1/5) 1 a b c V 15 (1/1000) ≤ ENNReal.ofReal (1/10:ℝ) ∧
    0 < Real.log ‖(qsiHankelImplemented (1/10) (by norm_num)).sourceTMSVOutputPT 1 (by norm_num)‖ ∧
    ¬ (qsiHankelImplemented (1/10) (by norm_num)).IsEntanglementBreaking

theorem originalHankelAccuracyWithEntanglement_checked : OriginalHankelAccuracyWithEntanglement :=
  qsi_hankel_accuracy_with_entanglement

end Mukanov.PaperSpecV37

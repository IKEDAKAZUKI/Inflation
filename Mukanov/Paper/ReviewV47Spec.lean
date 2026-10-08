import Mukanov.Bosonic.OriginalObservationSeparation

/-! Full quantified original-source propositions for review v47. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mukanov.PaperSpecV47
open Mukanov.Bosonic Mukanov.Bosonic.FockTraceClass Set
open scoped Matrix.Norms.L2Operator

def IntegerProductRealSoundness : Prop :=
  ∀ {I J : Mukanov.IntegerInterval.Interval} {x y : ℝ} (hx : I.Contains x) (hy : J.Contains y),
    (Mukanov.IntegerInterval.mul I J).Contains (x*y)

theorem integerProductRealSoundness_checked : IntegerProductRealSoundness :=
  @Mukanov.IntegerInterval.mul_sound

def IntegerDyadicConversionSoundness : Prop :=
  ∀ {I : DyadicInterval} {x : ℝ} (hx : I.Contains x),
    (Mukanov.IntegerInterval.ofDyadic I).Contains x

theorem integerDyadicConversionSoundness_checked : IntegerDyadicConversionSoundness :=
  @Mukanov.IntegerInterval.of_dyadic_sound

def OriginalPointwiseErrorPolynomial : Prop :=
  ∀ (p : List ℤ) (e : ℚ) {u x : ℝ}
    (he : |x-integerPolynomial p u/(2:ℝ)^128| ≤ (e:ℝ)),
    Mukanov.IntegerIntervalPolynomial.ContainsAt (Mukanov.IntegerIntervalPolynomial.withError p e) u x

theorem originalPointwiseErrorPolynomial_checked : OriginalPointwiseErrorPolynomial :=
  @Mukanov.IntegerIntervalPolynomial.error_contains

def OriginalCorrelationPolynomialSoundness : Prop :=
  ∀ {P : Mukanov.IntegerPolynomialMatrix.PMatrix} {u : ℝ} {M : Mat4} (hP : Mukanov.IntegerPolynomialMatrix.ContainsAt P u M),
    IntegerIntervalPolynomial.ContainsAt (Mukanov.IntegerPolynomialMatrix.correlation P) u (curvatureCorrelationFactor (symplecticVacuumCovariance M))

theorem originalCorrelationPolynomialSoundness_checked : OriginalCorrelationPolynomialSoundness :=
  @Mukanov.IntegerPolynomialMatrix.correlation_contains

def OriginalODEPolynomialSoundness : Prop :=
  ∀ (i : Fin 618) (he : observationErrorCheck (originalCellAt i))
    {N : ℝ} (hN : N ∈ Icc ((originalCellAt i).left:ℝ) ((originalCellAt i).right:ℝ)),
    IntegerPolynomialMatrix.ContainsAt (Mukanov.Bosonic.IntegerObservation.polynomial (originalCellAt i))
      ((originalCellAt i).coordinate N) (finiteTurnCertificateFrame originalFiniteTurn N)

theorem originalODEPolynomialSoundness_checked : OriginalODEPolynomialSoundness :=
  @Mukanov.Bosonic.IntegerObservation.polynomial_contains

def SameOriginalReferenceSoundness : Prop :=
  ∀ (i : Fin 618) (he : observationErrorCheck (originalCellAt i))
    {N : ℝ} (hN : N ∈ Icc ((originalCellAt i).left:ℝ) ((originalCellAt i).right:ℝ)),
    IntegerPolynomialMatrix.ContainsAt (Mukanov.Bosonic.IntegerObservation.referencePolynomial (originalCellAt i))
      ((originalCellAt i).coordinate N) (finiteTurnNFundamental originalFiniteTurn N)

theorem sameOriginalReferenceSoundness_checked : SameOriginalReferenceSoundness :=
  @Mukanov.Bosonic.IntegerObservation.reference_contains

def SameOriginalResponseSoundness : Prop :=
  ∀ (i : Fin 618) (he : observationErrorCheck (originalCellAt i))
    {N : ℝ} (hN : N ∈ Icc ((originalCellAt i).left:ℝ) ((originalCellAt i).right:ℝ)),
    IntegerPolynomialMatrix.ContainsAt (Mukanov.Bosonic.IntegerObservation.responsePolynomial (originalCellAt i))
      ((originalCellAt i).coordinate N) (finiteTurnFlow originalFiniteTurn (finiteTurnAtEfold originalFiniteTurn N))

theorem sameOriginalResponseSoundness_checked : SameOriginalResponseSoundness :=
  @Mukanov.Bosonic.IntegerObservation.response_contains

def EveryRealPointWindowSoundness : Prop :=
  ∀ (w : ObservationWindow) (hw : Mukanov.Bosonic.IntegerObservation.Valid w)
    {N : ℝ} (hN : w.time.Contains N),
    0<finiteTurnXi originalFiniteTurn N ∧ w.zone.Holds N

theorem everyRealPointWindowSoundness_checked : EveryRealPointWindowSoundness :=
  @Mukanov.Bosonic.IntegerObservation.window_sound

def ClosedOriginalObservationCertificate : Prop :=
  ∀ N ∈ finiteTurnObservationInterval,
      0<finiteTurnXi originalFiniteTurn N ∧
      (finiteTurnResponseDet originalFiniteTurn N=0 ↔ N=observedRootOne ∨ N=observedRootTwo) ∧
      (finiteTurnResponseDet originalFiniteTurn N<0 ↔ observedRootOne<N ∧ N<observedRootTwo)

theorem closedOriginalObservationCertificate_checked : ClosedOriginalObservationCertificate :=
  @Mukanov.Bosonic.original_observation_full_certificate

def OriginalObservationXiNonnegative : Prop :=
  ∀ N ∈ finiteTurnObservationInterval,0 ≤ finiteTurnXi originalFiniteTurn N

theorem originalObservationXiNonnegative_checked : OriginalObservationXiNonnegative :=
  @Mukanov.Bosonic.original_observation_Xi_nonnegative

def OriginalObservationPurityDerivative : Prop :=
  ∀ {N : ℝ}
    (hN : N ∈ finiteTurnObservationInterval),
    deriv (finiteTurnOperatorPurity originalFiniteTurn) N<0

theorem originalObservationPurityDerivative_checked : OriginalObservationPurityDerivative :=
  @Mukanov.Bosonic.original_observation_purity_derivative_negative

def OriginalObservationStrictPurity : Prop :=
  StrictAntiOn (finiteTurnOperatorPurity originalFiniteTurn) finiteTurnObservationInterval

theorem originalObservationStrictPurity_checked : OriginalObservationStrictPurity :=
  @Mukanov.Bosonic.original_observation_purity_strict_antitone

def OriginalObservationPurityAntitone : Prop :=
  AntitoneOn (finiteTurnOperatorPurity originalFiniteTurn) finiteTurnObservationInterval

theorem originalObservationPurityAntitone_checked : OriginalObservationPurityAntitone :=
  @Mukanov.Bosonic.original_observation_purity_antitone

def OriginalObservationAllRoots : Prop :=
  ∀ N ∈ finiteTurnObservationInterval,
      finiteTurnResponseDet originalFiniteTurn N=0 ↔ N=observedRootOne ∨ N=observedRootTwo

theorem originalObservationAllRoots_checked : OriginalObservationAllRoots :=
  @Mukanov.Bosonic.original_observation_root_exclusion

def OriginalObservationNegativeRegion : Prop :=
  ∀ N ∈ finiteTurnObservationInterval,
      finiteTurnResponseDet originalFiniteTurn N<0 ↔ observedRootOne<N ∧ N<observedRootTwo

theorem originalObservationNegativeRegion_checked : OriginalObservationNegativeRegion :=
  @Mukanov.Bosonic.original_observation_negative_region

def OriginalObservationPositiveRegions : Prop :=
  ∀ N ∈ finiteTurnObservationInterval,
      0<finiteTurnResponseDet originalFiniteTurn N ↔ N<observedRootOne ∨ observedRootTwo<N

theorem originalObservationPositiveRegions_checked : OriginalObservationPositiveRegions :=
  @Mukanov.Bosonic.original_observation_positive_region

def OriginalRootsInPhysicalDomain : Prop :=
  observedRootOne ∈ finiteTurnObservationInterval ∧ observedRootTwo ∈ finiteTurnObservationInterval

theorem originalRootsInPhysicalDomain_checked : OriginalRootsInPhysicalDomain :=
  @Mukanov.Bosonic.original_observation_roots_in_domain

def OriginalClosedIntervalEB : Prop :=
  ∀ N ∈ Icc observedRootOne observedRootTwo,
      (finiteTurnReplacementChannel originalFiniteTurn (finiteTurnAtEfold originalFiniteTurn N)).IsEntanglementBreaking

theorem originalClosedIntervalEB_checked : OriginalClosedIntervalEB :=
  @Mukanov.Bosonic.original_observation_EB_between_roots

def OriginalFiniteEnergyEBInterval : Prop :=
  ∀ (n : ℝ) (hn : 0<n),
    ∀ N ∈ Icc observedRootOne observedRootTwo,
      Real.log ‖(finiteTurnReplacementChannel originalFiniteTurn (finiteTurnAtEfold originalFiniteTurn N)).sourceTMSVOutputPT n hn‖=0

theorem originalFiniteEnergyEBInterval_checked : OriginalFiniteEnergyEBInterval :=
  @Mukanov.Bosonic.original_observation_finite_source_zero_between_roots

def OriginalObservationCPIndivisibility : Prop :=
  ¬ FockChannel.IsCPDivisibleOn finiteTurnObservationInterval
      (fun N => finiteTurnReplacementChannel originalFiniteTurn (finiteTurnAtEfold originalFiniteTurn N))

theorem originalObservationCPIndivisibility_checked : OriginalObservationCPIndivisibility :=
  @Mukanov.Bosonic.original_observation_not_CP_divisible

def OriginalFiniteTurnMainCertificate : Prop :=
  ∃ N1 N2 : ℝ,
      N1 ∈ Icc (originalRootOneLower:ℝ) (originalRootOneUpper:ℝ) ∧
      N2 ∈ Icc (originalRootTwoLower:ℝ) (originalRootTwoUpper:ℝ) ∧ N1<N2 ∧
      (∀ N ∈ finiteTurnObservationInterval,
        finiteTurnResponseDet originalFiniteTurn N=0 ↔ N=N1 ∨ N=N2) ∧
      (∀ N ∈ finiteTurnObservationInterval,
        finiteTurnResponseDet originalFiniteTurn N<0 ↔ N1<N ∧ N<N2) ∧
      (∀ N ∈ finiteTurnObservationInterval,
        0<finiteTurnResponseDet originalFiniteTurn N ↔ N<N1 ∨ N2<N) ∧
      (∀ N ∈ Icc N1 N2,
        (finiteTurnReplacementChannel originalFiniteTurn (finiteTurnAtEfold originalFiniteTurn N)).IsEntanglementBreaking) ∧
      AntitoneOn (finiteTurnOperatorPurity originalFiniteTurn) finiteTurnObservationInterval ∧
      ((13/200:ℝ)<Real.log ‖(finiteTurnReplacementChannel originalFiniteTurn
        (finiteTurnAtEfold originalFiniteTurn 6)).sourceTMSVOutputPT (1/5) (by norm_num)‖ ∧
        Real.log ‖(finiteTurnReplacementChannel originalFiniteTurn
        (finiteTurnAtEfold originalFiniteTurn 6)).sourceTMSVOutputPT (1/5) (by norm_num)‖<(3/40:ℝ)) ∧
      ((799/2000:ℝ)<finiteTurnOperatorPurity originalFiniteTurn 6 ∧
        finiteTurnOperatorPurity originalFiniteTurn 6<(801/2000:ℝ)) ∧
      ¬ FockChannel.IsCPDivisibleOn finiteTurnObservationInterval
        (fun N => finiteTurnReplacementChannel originalFiniteTurn (finiteTurnAtEfold originalFiniteTurn N))

theorem originalFiniteTurnMainCertificate_checked : OriginalFiniteTurnMainCertificate :=
  @Mukanov.Bosonic.original_finite_turn_observation_separation

def OriginalPurityDomainDistinction : Prop :=
  AntitoneOn (finiteTurnOperatorPurity originalFiniteTurn)
      (Icc (finiteN originalFiniteTurn.epsilon 20) 6) ∧
    ¬ AntitoneOn (finiteTurnOperatorPurity originalFiniteTurn)
      (Icc (finiteN originalFiniteTurn.epsilon 250) 6)

theorem originalPurityDomainDistinction_checked : OriginalPurityDomainDistinction :=
  @Mukanov.Bosonic.original_purity_domain_separation

def OriginalFiniteSourceInvariants : Prop :=
  ((28496/10000:ℝ) ≤ Sp4.symplecticDelta (fifthSourcePT Mukanov.Bosonic.finalFifthGaussian.toOneModeGaussianData) ∧
      Sp4.symplecticDelta (fifthSourcePT Mukanov.Bosonic.finalFifthGaussian.toOneModeGaussianData) ≤ 28509/10000) ∧
    ((5764/10000:ℝ) ≤ Matrix.det (fifthSourcePT Mukanov.Bosonic.finalFifthGaussian.toOneModeGaussianData) ∧
      Matrix.det (fifthSourcePT Mukanov.Bosonic.finalFifthGaussian.toOneModeGaussianData) ≤ 5769/10000)

theorem originalFiniteSourceInvariants_checked : OriginalFiniteSourceInvariants :=
  @Mukanov.Bosonic.original_final_fifth_invariants

def OriginalFiniteEnergyNegativityRounding : Prop :=
  (13/200:ℝ)<Real.log ‖(finiteTurnReplacementChannel originalFiniteTurn
      (finiteTurnAtEfold originalFiniteTurn 6)).sourceTMSVOutputPT (1/5) (by norm_num)‖ ∧
    Real.log ‖(finiteTurnReplacementChannel originalFiniteTurn
      (finiteTurnAtEfold originalFiniteTurn 6)).sourceTMSVOutputPT (1/5) (by norm_num)‖<(3/40:ℝ)

theorem originalFiniteEnergyNegativityRounding_checked : OriginalFiniteEnergyNegativityRounding :=
  @Mukanov.Bosonic.original_final_negativity_rounding

def OriginalInitialTransientXi : Prop :=
  finiteTurnXi originalFiniteTurn (Mukanov.Bosonic.earlyTransientTime:ℝ)<0

theorem originalInitialTransientXi_checked : OriginalInitialTransientXi :=
  @Mukanov.Bosonic.original_early_transient_Xi_negative

def OriginalInitialTransientDerivative : Prop :=
  0<deriv (finiteTurnOperatorPurity originalFiniteTurn) (Mukanov.Bosonic.earlyTransientTime:ℝ)

theorem originalInitialTransientDerivative_checked : OriginalInitialTransientDerivative :=
  @Mukanov.Bosonic.original_early_transient_purity_derivative_positive

def OriginalInitialTransientChronology : Prop :=
  finiteN originalFiniteTurn.epsilon 250 < (Mukanov.Bosonic.earlyTransientTime:ℝ) ∧
      (Mukanov.Bosonic.earlyTransientTime:ℝ) < finiteN originalFiniteTurn.epsilon 20 ∧ (Mukanov.Bosonic.earlyTransientTime:ℝ) < 6

theorem originalInitialTransientChronology_checked : OriginalInitialTransientChronology :=
  @Mukanov.Bosonic.original_early_transient_chronology

def OriginalInitialDomainCounterexample : Prop :=
  ¬ AntitoneOn (finiteTurnOperatorPurity originalFiniteTurn)
      (Icc (finiteN originalFiniteTurn.epsilon 250) 6)

theorem originalInitialDomainCounterexample_checked : OriginalInitialDomainCounterexample :=
  @Mukanov.Bosonic.original_not_antitone_from_initial

end Mukanov.PaperSpecV47

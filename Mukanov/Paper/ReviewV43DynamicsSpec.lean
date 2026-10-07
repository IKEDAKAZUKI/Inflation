import Mukanov.Bosonic.MSHilbertEvolution
import Mukanov.Bosonic.SymplecticDilation
import Mukanov.Bosonic.GaussianRetainedDilation
import Mukanov.Bosonic.GlobalUVHilbert

/-! Independently stated original-source propositions. The definitions spell out
all quantified inputs and conclusions. Their checked theorems invoke the
constructive proofs. No statement is replaced by a type alias or assumed goal. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mukanov.PaperDynamicsSpecV43
open Mukanov.Bosonic Mukanov.Bosonic.FockTraceClass Mukanov.Sp4
open MeasureTheory Set Filter Topology InnerProductSpace
open scoped ComplexOrder Matrix.Norms.L2Operator

def OriginalMSFrameImplementation : Prop :=
  ∀ {r m2 xStar ell : ℝ} (hr : r ≠ 0) (he : 0 < ell) (hs : ell ≤ xStar) (x : MSTailScale r ell),
    ImplementsJoint (msHilbertFrame (m2 := m2) hr he hs x)
      (msCanonicalW (m2 := m2) hr he hs x.val)

theorem originalMSFrameImplementation_checked : OriginalMSFrameImplementation := by
  intro r m2 xStar ell hr he hs x
  exact Mukanov.Bosonic.ms_hilbert_frame_implements (m2 := m2) hr he hs x

def OriginalMSTwoTime : Prop :=
  ∀ {r m2 xStar ell : ℝ} (hr : r ≠ 0) (he : 0 < ell) (hs : ell ≤ xStar) (x t : MSTailScale r ell),
    ImplementsJoint (msHilbertPropagator (m2 := m2) hr he hs x t)
      (fundamentalFlow (msCanonicalW (m2 := m2) hr he hs) x.val t.val)

theorem originalMSTwoTime_checked : OriginalMSTwoTime := by
  intro r m2 xStar ell hr he hs x t
  exact Mukanov.Bosonic.ms_hilbert_propagator_implements (m2 := m2) hr he hs x t

def OriginalMSIdentity : Prop :=
  ∀ {r m2 xStar ell : ℝ} (hr : r ≠ 0) (he : 0 < ell) (hs : ell ≤ xStar) (x : MSTailScale r ell),
    msHilbertPropagator (m2 := m2) hr he hs x x=LinearIsometryEquiv.refl ℂ _

theorem originalMSIdentity_checked : OriginalMSIdentity := by
  intro r m2 xStar ell hr he hs x
  exact Mukanov.Bosonic.ms_hilbert_propagator_identity (m2 := m2) hr he hs x

def OriginalMSComposition : Prop :=
  ∀ {r m2 xStar ell : ℝ} (hr : r ≠ 0) (he : 0 < ell) (hs : ell ≤ xStar) (x t u : MSTailScale r ell),
    (msHilbertPropagator (m2 := m2) hr he hs t u).trans
      (msHilbertPropagator (m2 := m2) hr he hs x t)=
        msHilbertPropagator (m2 := m2) hr he hs x u

theorem originalMSComposition_checked : OriginalMSComposition := by
  intro r m2 xStar ell hr he hs x t u
  exact Mukanov.Bosonic.ms_hilbert_propagator_composition (m2 := m2) hr he hs x t u

def OriginalMSBoundedWeyl : Prop :=
  ∀ {r m2 xStar ell : ℝ} (hr : r ≠ 0) (he : 0 < ell) (hs : ell ≤ xStar) (x t : MSTailScale r ell)
    (a : JointQuadratureDirection) (z : FockSpace (ℕ × ℕ)),
    jointWeyl a (msHilbertPropagator (m2 := m2) hr he hs x t z)=
      msHilbertPropagator (m2 := m2) hr he hs x t
        (jointWeyl (jointWeylPullback
          (fundamentalFlow (msCanonicalW (m2 := m2) hr he hs) x.val t.val) a) z)

theorem originalMSBoundedWeyl_checked : OriginalMSBoundedWeyl := by
  intro r m2 xStar ell hr he hs x t a z
  exact Mukanov.Bosonic.ms_original_fock_weyl (m2 := m2) hr he hs x t a z

def OriginalMSBDMoments : Prop :=
  ∀ {r m2 xStar ell : ℝ} (hr : r ≠ 0) (he : 0 < ell) (hs : ell ≤ xStar) (x : MSTailScale r ell),
    HasFiniteFockEnergy (msBDReference (m2 := m2) hr he hs x).operator ∧
      HasFockCovariance (msBDReference (m2 := m2) hr he hs x).operator 0
        (symplecticVacuumCovariance (msCanonicalW (m2 := m2) hr he hs x.val))

theorem originalMSBDMoments_checked : OriginalMSBDMoments := by
  intro r m2 xStar ell hr he hs x
  exact Mukanov.Bosonic.ms_bd_reference_moments (m2 := m2) hr he hs x

def OriginalMSBDCharacteristic : Prop :=
  ∀ {r m2 xStar ell : ℝ} (hr : r ≠ 0) (he : 0 < ell) (hs : ell ≤ xStar) (x : MSTailScale r ell) (a : JointQuadratureDirection),
    densityWeylCharacteristic (msBDReference (m2 := m2) hr he hs x) a=
      Complex.exp ((-jointQuadraticForm
        (symplecticVacuumCovariance (msCanonicalW (m2 := m2) hr he hs x.val)) a/2 : ℝ):ℂ)

theorem originalMSBDCharacteristic_checked : OriginalMSBDCharacteristic := by
  intro r m2 xStar ell hr he hs x a
  exact Mukanov.Bosonic.ms_bd_reference_characteristic (m2 := m2) hr he hs x a

def OriginalMSPositiveFrequencyDensity : Prop :=
  ∀ {r m2 xStar ell : ℝ} (hr : r ≠ 0) (he : 0 < ell) (hs : ell ≤ xStar) {M : ℝ → PositiveModes}
    (hM : PositiveFrequencyBoundary
      (fun y => (msUVData r m2 xStar ell).KoscRot y+(msUVData r m2 xStar ell).KremRot y)
      (msTailCutoff r ell) M) (x : MSTailScale r ell),
    HasFockCovariance (msBDReference (m2 := m2) hr he hs x).operator 0
      (modeCovariance (complexify4 ((msUVData r m2 xStar ell).rawFrame x.val)*M x.val))

theorem originalMSPositiveFrequencyDensity_checked : OriginalMSPositiveFrequencyDensity := by
  intro r m2 xStar ell hr he hs M hM x
  exact Mukanov.Bosonic.ms_bd_covariance_from_positive_frequency (m2 := m2) hr he hs (M := M) hM x

def OriginalMSBDTransport : Prop :=
  ∀ {r m2 xStar ell : ℝ} (hr : r ≠ 0) (he : 0 < ell) (hs : ell ≤ xStar) (x t : MSTailScale r ell),
    twoModePush (msHilbertPropagator (m2 := m2) hr he hs x t)
      (ofDensity (msBDReference (m2 := m2) hr he hs t))=
        ofDensity (msBDReference (m2 := m2) hr he hs x)

theorem originalMSBDTransport_checked : OriginalMSBDTransport := by
  intro r m2 xStar ell hr he hs x t
  exact Mukanov.Bosonic.ms_bd_same_density_transport (m2 := m2) hr he hs x t

def OriginalMSFiniteSurfaceMoments : Prop :=
  ∀ {r m2 xStar ell : ℝ} (hr : r ≠ 0) (he : 0 < ell) (hs : ell ≤ xStar) (x initial : MSTailScale r ell),
    HasFiniteFockEnergy (msFiniteSurfaceReference (m2 := m2) hr he hs x initial).operator ∧
      HasFockCovariance (msFiniteSurfaceReference (m2 := m2) hr he hs x initial).operator 0
        (symplecticVacuumCovariance
          (fundamentalFlow (msCanonicalW (m2 := m2) hr he hs) x.val initial.val))

theorem originalMSFiniteSurfaceMoments_checked : OriginalMSFiniteSurfaceMoments := by
  intro r m2 xStar ell hr he hs x initial
  exact Mukanov.Bosonic.ms_finite_surface_reference_moments (m2 := m2) hr he hs x initial

def OriginalMSFiniteSurfaceTransport : Prop :=
  ∀ {r m2 xStar ell : ℝ} (hr : r ≠ 0) (he : 0 < ell) (hs : ell ≤ xStar) (x t initial : MSTailScale r ell),
    twoModePush (msHilbertPropagator (m2 := m2) hr he hs x t)
      (ofDensity (msFiniteSurfaceReference (m2 := m2) hr he hs t initial))=
        ofDensity (msFiniteSurfaceReference (m2 := m2) hr he hs x initial)

theorem originalMSFiniteSurfaceTransport_checked : OriginalMSFiniteSurfaceTransport := by
  intro r m2 xStar ell hr he hs x t initial
  exact Mukanov.Bosonic.ms_finite_surface_same_density_transport (m2 := m2) hr he hs x t initial

def OriginalMSRetainedEnergy : Prop :=
  ∀ {r m2 xStar ell : ℝ} (hr : r ≠ 0) (he : 0 < ell) (hs : ell ≤ xStar) (t : MSTailScale r ell),
    HasFiniteOneModeEnergy (msRetainedEntropyDensity (m2 := m2) hr he hs t).operator

theorem originalMSRetainedEnergy_checked : OriginalMSRetainedEnergy := by
  intro r m2 xStar ell hr he hs t
  exact Mukanov.Bosonic.ms_retained_entropy_finite (m2 := m2) hr he hs t

def OriginalMSReplacementMoments : Prop :=
  ∀ {r m2 xStar ell : ℝ} (hr : r ≠ 0) (he : 0 < ell) (hs : ell ≤ xStar) (x t : MSTailScale r ell)
    (n : ℝ) (hn : 0 < n),
    let S := fundamentalFlow (msCanonicalW (m2 := m2) hr he hs) x.val t.val
    let sigma := msRetainedEntropyDensity (m2 := m2) hr he hs t
    let heSigma := ms_retained_entropy_finite (m2 := m2) hr he hs t
    HasFiniteFockEnergy ((msReplacementChannel (m2 := m2) hr he hs x t).sourceTMSVOutput n hn).val ∧
      HasFockCovariance ((msReplacementChannel (m2 := m2) hr he hs x t).sourceTMSVOutput n hn).val
        (preparedSourceMean S (oneModeMean sigma heSigma))
        (tmsvOutputCovariance (preparedMomentData S sigma heSigma) n)

theorem originalMSReplacementMoments_checked : OriginalMSReplacementMoments := by
  intro r m2 xStar ell hr he hs x t n hn
  exact Mukanov.Bosonic.ms_replacement_original_source_moments (m2 := m2) hr he hs x t n hn

def OriginalMSReplacementAllInput : Prop :=
  ∀ {r m2 xStar ell : ℝ}
    (hr : r ≠ 0) (he : 0 < ell) (hs : ell ≤ xStar)
    (x t : MSTailScale r ell) (T : FockTraceClass ℕ) (xi : WeylSpace),
    let S := fundamentalFlow (msCanonicalW (m2 := m2) hr he hs) x.val t.val
    actualWeylCharacteristic ((msReplacementChannel (m2 := m2) hr he hs x t).map T) xi=
      actualWeylCharacteristic T (weylPullback (systemBlock S) xi)*
        actualWeylCharacteristic (ofDensity (msRetainedEntropyDensity (m2 := m2) hr he hs t))
          (weylPullback (environmentBlock S) xi)

theorem originalMSReplacementAllInput_checked : OriginalMSReplacementAllInput := @Mukanov.Bosonic.ms_replacement_original_weyl

def OriginalMSReplacementGaussianLaw : Prop :=
  ∀ {r m2 xStar ell : ℝ}
    (hr : r ≠ 0) (he : 0 < ell) (hs : ell ≤ xStar) (x t : MSTailScale r ell),
    let W := msCanonicalW (m2 := m2) hr he hs
    let S := fundamentalFlow W x.val t.val
    ActualGaussianWeylLaw (msReplacementChannel (m2 := m2) hr he hs x t)
      (systemBlock S) (msChannelNoise (environmentBlock S)
        (block22 (symplecticVacuumCovariance (W t.val))))

theorem originalMSReplacementGaussianLaw_checked : OriginalMSReplacementGaussianLaw := @Mukanov.Bosonic.ms_original_gaussian_replacement_law

def OriginalMSPureGaussianLaw : Prop :=
  ∀ {r m2 xStar ell : ℝ}
    (hr : r ≠ 0) (he : 0 < ell) (hs : ell ≤ xStar) (x t : MSTailScale r ell),
    let S := fundamentalFlow (msCanonicalW (m2 := m2) hr he hs) x.val t.val
    ActualGaussianWeylLaw (msPureEnvironmentChannel (m2 := m2) hr he hs x t)
      (systemBlock S) (msChannelNoise (environmentBlock S) ((1/2 : ℝ) • (1 : Mat2)))

theorem originalMSPureGaussianLaw_checked : OriginalMSPureGaussianLaw := @Mukanov.Bosonic.ms_original_pure_environment_law

def OriginalGlobalUVHilbert : Prop :=
  ∀ {d : UVKernelData} {xMin cK : ℝ}
    (h : UVHypotheses d xMin cK)
    (hRaw : LocallyIntegrableOn d.rawGenerator (Ioi (0:ℝ)) volume)
    (hHam : ∀ᵐ t,0<t → (d.rawGenerator t).transpose*omega4+omega4*d.rawGenerator t=0),
    ∃ (W : ℝ → Mat4) (V : PositiveScale → JointFockUnitary),
      LocallyACMatrixOnIoi W 0 ∧
      (∀ᵐ t,0<t → HasDerivAt W (d.rawGenerator t*W t) t) ∧
      (∀ t>0,IsPaperSymplectic (W t)) ∧
      Tendsto (fun t => (d.rawFrame t)⁻¹*W t) atTop (𝓝 (1:Mat4)) ∧
      (∀ x, ImplementsJoint (V x) (W x.val)) ∧
      (∀ x t, ImplementsJoint (frameTwoTime V x t) (fundamentalFlow W x.val t.val)) ∧
      (∀ x t u, (frameTwoTime V t u).trans (frameTwoTime V x t)=frameTwoTime V x u) ∧
      (∀ x t, twoModePush (frameTwoTime V x t) (ofDensity (gaussianReferenceDensity (V t)))=
        ofDensity (gaussianReferenceDensity (V x))) ∧
      (∀ x, HasFiniteFockEnergy (gaussianReferenceDensity (V x)).operator ∧
        HasFockCovariance (gaussianReferenceDensity (V x)).operator 0 (symplecticVacuumCovariance (W x.val))) ∧
      (∀ x t, HasFiniteFockEnergy (finiteSurfaceDensity V x t).operator ∧
        HasFockCovariance (finiteSurfaceDensity V x t).operator 0
          (symplecticVacuumCovariance (fundamentalFlow W x.val t.val))) ∧
      (∀ t, HasFiniteOneModeEnergy (retainedEnvironmentDensity (gaussianReferenceDensity (V t))).operator) ∧
      (∀ (Sigma : ℝ → Mat4) (eps : ℝ → ℝ),
        (∀ t≥xMin,‖Sigma t-(1/2:ℝ) • (1:Mat4)‖ ≤ eps t) →
        Tendsto eps atTop (𝓝 (0:ℝ)) → ∀ x>0,
        ∃ C b : ℝ,0 ≤ C ∧ 0<b ∧
          (∀ t≥b,‖fundamentalFlow W x t*Sigma t*(fundamentalFlow W x t).transpose-
            symplecticVacuumCovariance (W x)‖ ≤ C*(d.epsUV t+eps t)) ∧
          Tendsto (fun t => fundamentalFlow W x t*Sigma t*(fundamentalFlow W x t).transpose)
            atTop (𝓝 (symplecticVacuumCovariance (W x))))

theorem originalGlobalUVHilbert_checked : OriginalGlobalUVHilbert := @Mukanov.Bosonic.original_global_uv_hilbert

def OriginalRetainedMarginalGaussian : Prop :=
  ∀ (rho : FockDensity (ℕ × ℕ))
    (V : JointPhaseMatrix)
    (hW : ∀ a : JointQuadratureDirection, densityWeylCharacteristic rho a=
      Complex.exp ((-jointQuadraticForm V a/2 : ℝ):ℂ)) (xi : WeylSpace),
    actualWeylCharacteristic (retainedEnvironment (ofDensity rho)) xi=
      Complex.exp ((-oneCovarianceForm (block22 V) xi/2 : ℝ):ℂ)

theorem originalRetainedMarginalGaussian_checked : OriginalRetainedMarginalGaussian := @Mukanov.Bosonic.actual_retained_gaussian_characteristic

def OriginalArbitraryRetainedGaussianDilation : Prop :=
  ∀ (U : JointFockUnitary) (S : JointPhaseMatrix)
    (hU : ImplementsJoint U S) (rho : FockDensity (ℕ × ℕ)) (V : JointPhaseMatrix)
    (hW : ∀ a : JointQuadratureDirection, densityWeylCharacteristic rho a=
      Complex.exp ((-jointQuadraticForm V a/2 : ℝ):ℂ)),
    ActualGaussianWeylLaw (retainedDilation U (ofDensity rho) ⟨rho.positive,rho.trace_one⟩)
      (systemBlock S) (msChannelNoise (environmentBlock S) (block22 V))

theorem originalArbitraryRetainedGaussianDilation_checked : OriginalArbitraryRetainedGaussianDilation := @Mukanov.Bosonic.actual_gaussian_retained_dilation

def OriginalArbitraryPureDilation : Prop :=
  ∀ (U : JointFockUnitary) (S : JointPhaseMatrix)
    (hU : ImplementsJoint U S),
    ActualGaussianWeylLaw (preparedDilation U numberVacuum number_vacuum_density)
      (systemBlock S) (msChannelNoise (environmentBlock S) ((1/2 : ℝ) • (1 : Mat2)))

theorem originalArbitraryPureDilation_checked : OriginalArbitraryPureDilation := @Mukanov.Bosonic.actual_pure_environment_dilation

end Mukanov.PaperDynamicsSpecV43

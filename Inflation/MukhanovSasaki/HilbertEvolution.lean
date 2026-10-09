import Inflation.MukhanovSasaki.ModelConstruction
import Inflation.Bosonic.TwoTimeFrame
import Inflation.Bosonic.PreparedSourceBridge

/-! Actual Hilbert evolution of the original canonical Mukhanov--Sasaki
fundamental matrix on its proved ultraviolet domain. One common frame gives
exact two-time composition and transports the same reference density. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open FockTraceClass

abbrev MSTailScale (r ell : ℝ) := {x : ℝ // msTailCutoff r ell < x}

variable {r m2 xStar ell : ℝ}
variable (hr : r ≠ 0) (he : 0 < ell) (hs : ell ≤ xStar)

def msHilbertFrame (x : MSTailScale r ell) : JointFockUnitary :=
  symplecticTwoUnitary (msCanonicalW (m2 := m2) hr he hs x.val)
    (msCanonicalW_symplectic hr he hs x.property)

theorem ms_hilbert_frame_implements (x : MSTailScale r ell) :
    ImplementsJoint (msHilbertFrame (m2 := m2) hr he hs x)
      (msCanonicalW (m2 := m2) hr he hs x.val) :=
  symplectic_two_implements _ _

def msHilbertPropagator (x t : MSTailScale r ell) : JointFockUnitary :=
  frameTwoTime (msHilbertFrame (m2 := m2) hr he hs) x t

theorem ms_hilbert_propagator_implements (x t : MSTailScale r ell) :
    ImplementsJoint (msHilbertPropagator (m2 := m2) hr he hs x t)
      (fundamentalFlow (msCanonicalW (m2 := m2) hr he hs) x.val t.val) :=
  frame_two_time_implements (fun y : MSTailScale r ell => msCanonicalW (m2 := m2) hr he hs y.val)
    (fun y => msCanonicalW_symplectic hr he hs y.property)
    (msHilbertFrame (m2 := m2) hr he hs) (ms_hilbert_frame_implements hr he hs) x t

theorem ms_hilbert_propagator_identity (x : MSTailScale r ell) :
    msHilbertPropagator (m2 := m2) hr he hs x x=LinearIsometryEquiv.refl ℂ _ :=
  frame_two_time_diagonal _ x

theorem ms_hilbert_propagator_composition (x t u : MSTailScale r ell) :
    (msHilbertPropagator (m2 := m2) hr he hs t u).trans
      (msHilbertPropagator (m2 := m2) hr he hs x t)=
        msHilbertPropagator (m2 := m2) hr he hs x u :=
  frame_two_time_comp _ x t u

theorem ms_original_fock_weyl (x t : MSTailScale r ell)
    (a : JointQuadratureDirection) (z : FockSpace (ℕ × ℕ)) :
    jointWeyl a (msHilbertPropagator (m2 := m2) hr he hs x t z)=
      msHilbertPropagator (m2 := m2) hr he hs x t
        (jointWeyl (jointWeylPullback
          (fundamentalFlow (msCanonicalW (m2 := m2) hr he hs) x.val t.val) a) z) :=
  ms_hilbert_propagator_implements hr he hs x t a z

def msBDReference (x : MSTailScale r ell) : FockDensity (ℕ × ℕ) :=
  gaussianReferenceDensity (msHilbertFrame (m2 := m2) hr he hs x)

theorem ms_bd_reference_moments (x : MSTailScale r ell) :
    HasFiniteFockEnergy (msBDReference (m2 := m2) hr he hs x).operator ∧
      HasFockCovariance (msBDReference (m2 := m2) hr he hs x).operator 0
        (symplecticVacuumCovariance (msCanonicalW (m2 := m2) hr he hs x.val)) :=
  implemented_reference_moments _ _ (ms_hilbert_frame_implements hr he hs x)

theorem ms_bd_reference_characteristic (x : MSTailScale r ell) (a : JointQuadratureDirection) :
    densityWeylCharacteristic (msBDReference (m2 := m2) hr he hs x) a=
      Complex.exp ((-jointQuadraticForm
        (symplecticVacuumCovariance (msCanonicalW (m2 := m2) hr he hs x.val)) a/2 : ℝ):ℂ) :=
  implemented_reference_characteristic _ _ (ms_hilbert_frame_implements hr he hs x) a

/-- The independently specified positive-frequency solution determines the
intrinsic covariance of this constructed density. -/
theorem ms_bd_covariance_from_positive_frequency {M : ℝ → PositiveModes}
    (hM : PositiveFrequencyBoundary
      (fun y => (msUVData r m2 xStar ell).KoscRot y+(msUVData r m2 xStar ell).KremRot y)
      (msTailCutoff r ell) M) (x : MSTailScale r ell) :
    HasFockCovariance (msBDReference (m2 := m2) hr he hs x).operator 0
      (modeCovariance (complexify4 ((msUVData r m2 xStar ell).rawFrame x.val)*M x.val)) := by
  rw [ms_boundary_raw_covariance hr he hs hM x.property]
  exact (ms_bd_reference_moments hr he hs x).2

theorem ms_bd_same_density_transport (x t : MSTailScale r ell) :
    twoModePush (msHilbertPropagator (m2 := m2) hr he hs x t)
      (ofDensity (msBDReference (m2 := m2) hr he hs t))=
        ofDensity (msBDReference (m2 := m2) hr he hs x) :=
  frame_reference_transport _ x t

def msFiniteSurfaceReference (x initial : MSTailScale r ell) : FockDensity (ℕ × ℕ) :=
  finiteSurfaceDensity (msHilbertFrame (m2 := m2) hr he hs) x initial

theorem ms_finite_surface_reference_moments (x initial : MSTailScale r ell) :
    HasFiniteFockEnergy (msFiniteSurfaceReference (m2 := m2) hr he hs x initial).operator ∧
      HasFockCovariance (msFiniteSurfaceReference (m2 := m2) hr he hs x initial).operator 0
        (symplecticVacuumCovariance
          (fundamentalFlow (msCanonicalW (m2 := m2) hr he hs) x.val initial.val)) :=
  implemented_reference_moments _ _ (ms_hilbert_propagator_implements hr he hs x initial)

theorem ms_finite_surface_same_density_transport (x t initial : MSTailScale r ell) :
    twoModePush (msHilbertPropagator (m2 := m2) hr he hs x t)
      (ofDensity (msFiniteSurfaceReference (m2 := m2) hr he hs t initial))=
        ofDensity (msFiniteSurfaceReference (m2 := m2) hr he hs x initial) :=
  finite_surface_transport _ x t initial

def msRetainedEntropyDensity (t : MSTailScale r ell) : FockDensity ℕ :=
  retainedEnvironmentDensity (msBDReference (m2 := m2) hr he hs t)

theorem ms_retained_entropy_finite (t : MSTailScale r ell) :
    HasFiniteOneModeEnergy (msRetainedEntropyDensity (m2 := m2) hr he hs t).operator :=
  retained_environment_finite_energy _ (ms_bd_reference_moments hr he hs t).1

/-- The original replacement channel, retaining exactly the reference entropy
marginal at t. Its FockChannel structure carries all-reference CPTP. -/
def msReplacementChannel (x t : MSTailScale r ell) : FockChannel ℕ ℕ :=
  retainedDilation (msHilbertPropagator (m2 := m2) hr he hs x t)
    (ofDensity (msBDReference (m2 := m2) hr he hs t))
    ⟨(msBDReference hr he hs t).positive,(msBDReference hr he hs t).trace_one⟩

def msPureEnvironmentChannel (x t : MSTailScale r ell) : FockChannel ℕ ℕ :=
  preparedDilation (msHilbertPropagator (m2 := m2) hr he hs x t) numberVacuum number_vacuum_density

/-- The external TMSV reference is distinct from the retained entropy mode.
Original reduced-output energy and all covariance entries are conclusions. -/
theorem ms_replacement_original_source_moments (x t : MSTailScale r ell)
    (n : ℝ) (hn : 0 < n) :
    let S := fundamentalFlow (msCanonicalW (m2 := m2) hr he hs) x.val t.val
    let sigma := msRetainedEntropyDensity (m2 := m2) hr he hs t
    let heSigma := ms_retained_entropy_finite (m2 := m2) hr he hs t
    HasFiniteFockEnergy ((msReplacementChannel (m2 := m2) hr he hs x t).sourceTMSVOutput n hn).val ∧
      HasFockCovariance ((msReplacementChannel (m2 := m2) hr he hs x t).sourceTMSVOutput n hn).val
        (preparedSourceMean S (oneModeMean sigma heSigma))
        (tmsvOutputCovariance (preparedMomentData S sigma heSigma) n) :=
  retained_source_original_moments _ _ (ms_hilbert_propagator_implements hr he hs x t)
    (msBDReference hr he hs t) (ms_bd_reference_moments hr he hs t).1 n hn

end Inflation.Bosonic

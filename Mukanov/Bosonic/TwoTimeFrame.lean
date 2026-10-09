import Mukanov.Bosonic.TwoModeGaussianStates
import Mukanov.Bosonic.RetainedEnvironmentMoments

/-! Two-time Hilbert evolution from one common frame. Exact composition is
obtained before densities and retained marginals are formed. A pointwise frame
is sufficient here; strong continuity and generator differentiation are separate. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mukanov.Bosonic
open FockTraceClass

 def frameTwoTime {ι : Type*} (V : ι → JointFockUnitary) (x t : ι) : JointFockUnitary :=
  (V t).symm.trans (V x)

 theorem frame_two_time_diagonal {ι : Type*} (V : ι → JointFockUnitary) (x : ι) :
    frameTwoTime V x x=LinearIsometryEquiv.refl ℂ _ := by
  ext z
  simp [frameTwoTime]

 theorem frame_two_time_comp {ι : Type*} (V : ι → JointFockUnitary) (x t u : ι) :
    (frameTwoTime V t u).trans (frameTwoTime V x t)=frameTwoTime V x u := by
  ext z
  simp [frameTwoTime]

 theorem frame_two_time_symm {ι : Type*} (V : ι → JointFockUnitary) (x t : ι) :
    (frameTwoTime V x t).symm=frameTwoTime V t x := by
  ext z
  simp [frameTwoTime]

 theorem frame_two_time_implements {ι : Type*} (W : ι → JointPhaseMatrix)
    (hW : ∀ x, W x*omega4*(W x).transpose=omega4)
    (V : ι → JointFockUnitary) (hV : ∀ x, ImplementsJoint (V x) (W x)) (x t : ι) :
    ImplementsJoint (frameTwoTime V x t) (W x*(W t)⁻¹) :=
  implements_joint_comp (V x) (V t).symm _ _ (hV x)
    (implements_joint_inverse (V t) (W t) (W t)⁻¹ (hV t) (paperSymplectic_inv_mul (hW t)))

 theorem frame_trace_composition {ι : Type*} (V : ι → JointFockUnitary) (x t u : ι)
    (T : FockTraceClass (ℕ × ℕ)) :
    twoModePush (frameTwoTime V x t) (twoModePush (frameTwoTime V t u) T)=
      twoModePush (frameTwoTime V x u) T := by
  rw [two_mode_push_comp,frame_two_time_comp]

 theorem frame_reference_transport {ι : Type*} (V : ι → JointFockUnitary) (x t : ι) :
    twoModePush (frameTwoTime V x t) (ofDensity (gaussianReferenceDensity (V t)))=
      ofDensity (gaussianReferenceDensity (V x)) := by
  change twoModePush (frameTwoTime V x t) (twoModePush (V t) (ofDensity jointNumberVacuum))=_
  rw [two_mode_push_comp]
  have he : (V t).trans (frameTwoTime V x t)=V x := by
    ext z
    simp [frameTwoTime]
  rw [he]
  rfl

 def finiteSurfaceDensity {ι : Type*} (V : ι → JointFockUnitary) (x initial : ι) :
    FockDensity (ℕ × ℕ) := gaussianReferenceDensity (frameTwoTime V x initial)

 theorem finite_surface_transport {ι : Type*} (V : ι → JointFockUnitary) (x t initial : ι) :
    twoModePush (frameTwoTime V x t) (ofDensity (finiteSurfaceDensity V t initial))=
      ofDensity (finiteSurfaceDensity V x initial) := by
  change twoModePush (frameTwoTime V x t)
    (twoModePush (frameTwoTime V t initial) (ofDensity jointNumberVacuum))=_
  rw [frame_trace_composition]
  rfl

 theorem frame_reference_moments {ι : Type*} (W : ι → JointPhaseMatrix)
    (V : ι → JointFockUnitary) (hV : ∀ x, ImplementsJoint (V x) (W x)) (x : ι) :
    HasFiniteFockEnergy (gaussianReferenceDensity (V x)).operator ∧
      HasFockCovariance (gaussianReferenceDensity (V x)).operator 0 (symplecticVacuumCovariance (W x)) :=
  implemented_reference_moments (V x) (W x) (hV x)

 theorem finite_surface_moments {ι : Type*} (W : ι → JointPhaseMatrix)
    (hW : ∀ x, W x*omega4*(W x).transpose=omega4)
    (V : ι → JointFockUnitary) (hV : ∀ x, ImplementsJoint (V x) (W x)) (x initial : ι) :
    HasFiniteFockEnergy (finiteSurfaceDensity V x initial).operator ∧
      HasFockCovariance (finiteSurfaceDensity V x initial).operator 0
        (symplecticVacuumCovariance (W x*(W initial)⁻¹)) :=
  implemented_reference_moments _ _ (frame_two_time_implements W hW V hV x initial)

/-- Actual retained marginal of the SAME uninterrupted reference evolution. -/
 theorem frame_retained_environment_finite {ι : Type*} (W : ι → JointPhaseMatrix)
    (V : ι → JointFockUnitary) (hV : ∀ x, ImplementsJoint (V x) (W x)) (t : ι) :
    HasFiniteOneModeEnergy (retainedEnvironmentDensity (gaussianReferenceDensity (V t))).operator :=
  retained_environment_finite_energy _ (frame_reference_moments W V hV t).1

/-- Existence on one common frame for any original symplectic matrix family. -/
 theorem actual_symplectic_frame {ι : Type*} (W : ι → JointPhaseMatrix)
    (hW : ∀ x, W x*omega4*(W x).transpose=omega4) :
    ∃ V : ι → JointFockUnitary,
      (∀ x, ImplementsJoint (V x) (W x)) ∧
      (∀ x t, ImplementsJoint (frameTwoTime V x t) (W x*(W t)⁻¹)) ∧
      (∀ x t u, (frameTwoTime V t u).trans (frameTwoTime V x t)=frameTwoTime V x u) ∧
      (∀ x t, twoModePush (frameTwoTime V x t) (ofDensity (gaussianReferenceDensity (V t)))=
        ofDensity (gaussianReferenceDensity (V x))) := by
  let V := fun x => symplecticTwoUnitary (W x) (hW x)
  have hv : ∀ x, ImplementsJoint (V x) (W x) := fun x => symplectic_two_implements (W x) (hW x)
  exact ⟨V,hv,frame_two_time_implements W hW V hv,frame_two_time_comp V,frame_reference_transport V⟩

end Mukanov.Bosonic

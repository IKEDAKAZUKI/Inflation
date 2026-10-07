import Mukanov.Persistent.L1UVCompletion
import Mukanov.Bosonic.TwoTimeFrame

/-! The original locally-L1 global construction now has actual Hilbert
implementers, exact common-frame propagation and actual finite-energy densities.
The state-limit assertion remains the manuscript's covariance assertion. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mukanov.Bosonic
open FockTraceClass MeasureTheory Set Filter Topology
open scoped Matrix.Norms.L2Operator

abbrev PositiveScale := {x : ℝ // 0 < x}

/-- No matrix family or implementing unitary is supplied by the caller.
The original raw kernel hypotheses construct both on the whole positive half-line. -/
theorem original_global_uv_hilbert {d : UVKernelData} {xMin cK : ℝ}
    (h : UVHypotheses d xMin cK)
    (hRaw : LocallyIntegrableOn d.rawGenerator (Ioi (0:ℝ)) volume)
    (hHam : ∀ᵐ t,0<t → (d.rawGenerator t).transpose*omega4+omega4*d.rawGenerator t=0) :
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
            atTop (𝓝 (symplecticVacuumCovariance (W x)))) := by
  obtain ⟨W,hAC,hODE,hS,hNorm,hUncertainty,hState,hPeriod,hCP⟩ :=
    uv_L1_global_state_channel h hRaw hHam
  let V : PositiveScale → JointFockUnitary := fun x => symplecticTwoUnitary (W x.val) (hS x.val x.property)
  have hV : ∀ x : PositiveScale, ImplementsJoint (V x) (W x.val) :=
    fun x => symplectic_two_implements _ _
  have hWS : ∀ x : PositiveScale, W x.val*omega4*(W x.val).transpose=omega4 :=
    fun x => hS x.val x.property
  refine ⟨W,V,hAC,hODE,hS,hNorm,hV,?_,frame_two_time_comp V,
    frame_reference_transport V,?_,?_,?_,hState⟩
  · exact frame_two_time_implements (fun x : PositiveScale => W x.val) hWS V hV
  · exact frame_reference_moments (fun x : PositiveScale => W x.val) V hV
  · exact finite_surface_moments (fun x : PositiveScale => W x.val) hWS V hV
  · exact frame_retained_environment_finite (fun x : PositiveScale => W x.val) V hV

end Mukanov.Bosonic

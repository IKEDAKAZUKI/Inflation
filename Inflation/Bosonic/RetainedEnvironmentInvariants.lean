import Inflation.Bosonic.GaussianRetainedDilation
import Inflation.Gaussian.RetainedEnvironmentBounds

/-!
# Operator-channel identification of retained noise

The time-dependent marginal used in the invariant estimates is the entropy
marginal of the same reference density in the replacement-channel construction.
The characteristic identity holds for every complex trace-class input.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open FockTraceClass

/-- The noise in the retained-periodicity theorem is the noise of the
actual all-input replacement map with the specified reference state. -/
theorem actual_retained_reference_flow_law (W : ℝ → Mat4) (x t : ℝ)
    (U : JointFockUnitary) (hU : ImplementsJoint U (fundamentalFlow W x t))
    (rho : FockDensity (ℕ × ℕ))
    (hRho : ∀ a : JointQuadratureDirection, densityWeylCharacteristic rho a =
      Complex.exp ((-jointQuadraticForm (symplecticVacuumCovariance (W t)) a / 2 : ℝ) : ℂ)) :
    ActualGaussianWeylLaw
      (retainedDilation U (ofDensity rho) ⟨rho.positive, rho.trace_one⟩)
      (systemBlock (fundamentalFlow W x t)) (retainedFlowNoise W x t) :=
  actual_gaussian_retained_dilation U _ hU rho _ hRho

/-- Direct specialization to the constructed Mukhanov–Sasaki replacement channel. -/
theorem ms_retained_environment_weyl_law {r m2 xStar ell : ℝ}
    (hr : r ≠ 0) (he : 0 < ell) (hs : ell ≤ xStar) (x t : MSTailScale r ell) :
    let W := msCanonicalW (m2 := m2) hr he hs
    ActualGaussianWeylLaw (msReplacementChannel (m2 := m2) hr he hs x t)
      (systemBlock (fundamentalFlow W x.val t.val)) (retainedFlowNoise W x.val t.val) :=
  ms_original_gaussian_replacement_law hr he hs x t

/-- One common Hilbert frame for the same positive-scale symplectic flow. -/
def flowReferenceFrame (W : ℝ → Mat4) (hW : ∀ u > 0, IsPaperSymplectic (W u))
    (t : {u : ℝ // 0 < u}) : JointFockUnitary :=
  symplecticTwoUnitary (W t.val) (hW t.val t.property)

def flowReferenceDensity (W : ℝ → Mat4) (hW : ∀ u > 0, IsPaperSymplectic (W u))
    (t : {u : ℝ // 0 < u}) : FockDensity (ℕ × ℕ) :=
  gaussianReferenceDensity (flowReferenceFrame W hW t)

/-- The actual replacement channel retains the entropy marginal of the
constructed joint reference density at its own preparation scale. -/
def flowRetainedChannel (W : ℝ → Mat4) (hW : ∀ u > 0, IsPaperSymplectic (W u))
    (x t : {u : ℝ // 0 < u}) : FockChannel ℕ ℕ :=
  retainedDilation (frameTwoTime (flowReferenceFrame W hW) x t)
    (ofDensity (flowReferenceDensity W hW t))
    ⟨(flowReferenceDensity W hW t).positive, (flowReferenceDensity W hW t).trace_one⟩

theorem flow_reference_frame_implements (W : ℝ → Mat4)
    (hW : ∀ u > 0, IsPaperSymplectic (W u)) (t : {u : ℝ // 0 < u}) :
    ImplementsJoint (flowReferenceFrame W hW t) (W t.val) :=
  symplectic_two_implements _ _

/-- The reference density has finite energy and the exact covariance used
in the retained-environment rate estimates. -/
theorem flow_reference_density_moments (W : ℝ → Mat4)
    (hW : ∀ u > 0, IsPaperSymplectic (W u)) (t : {u : ℝ // 0 < u}) :
    HasFiniteFockEnergy (flowReferenceDensity W hW t).operator ∧
      HasFockCovariance (flowReferenceDensity W hW t).operator 0
        (symplecticVacuumCovariance (W t.val)) :=
  implemented_reference_moments _ _ (flow_reference_frame_implements W hW t)

/-- Exact transport of the same constructed reference density. -/
theorem flow_reference_density_transport (W : ℝ → Mat4)
    (hW : ∀ u > 0, IsPaperSymplectic (W u)) (x t : {u : ℝ // 0 < u}) :
    twoModePush (frameTwoTime (flowReferenceFrame W hW) x t)
      (ofDensity (flowReferenceDensity W hW t)) =
        ofDensity (flowReferenceDensity W hW x) :=
  frame_reference_transport (flowReferenceFrame W hW) x t

/-- All-input Weyl action of the constructed retained channel, for the exact
same matrix W and preparation-dependent environment appearing in the bounds. -/
theorem flow_retained_channel_weyl_law (W : ℝ → Mat4)
    (hW : ∀ u > 0, IsPaperSymplectic (W u)) (x t : {u : ℝ // 0 < u}) :
    ActualGaussianWeylLaw (flowRetainedChannel W hW x t)
      (systemBlock (fundamentalFlow W x.val t.val)) (retainedFlowNoise W x.val t.val) := by
  apply actual_retained_reference_flow_law
  · exact frame_two_time_implements (fun u : {v : ℝ // 0 < v} => W u.val)
      (fun u => hW u.val u.property) (flowReferenceFrame W hW)
      (flow_reference_frame_implements W hW) x t
  · exact implemented_reference_characteristic _ _ (flow_reference_frame_implements W hW t)

end Inflation.Bosonic

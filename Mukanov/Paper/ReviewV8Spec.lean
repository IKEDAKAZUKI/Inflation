import Mukanov.Persistent.UVPositiveScale
import Mukanov.Gaussian.OneEnvironmentContinuity

namespace Mukanov.PaperSpecV8
open MeasureTheory Set Filter Topology
open scoped Matrix.Norms.L2Operator ComplexOrder

/-- The normalized solution is independent of the admissible cutoff. -/
def CutoffIndependence : Prop :=
  ∀ (F G K : ℝ → Mat4) (a b : ℝ),
    (∀ x>a,HasDerivAt F (K x*F x) x) →
    (∀ x>b,HasDerivAt G (K x*G x) x) →
    (∀ x>a,(K x).transpose*omega4+omega4*K x=0) →
    Tendsto F atTop (𝓝 (1:Mat4)) → Tendsto G atTop (𝓝 (1:Mat4)) →
    ∀ x>max a b,F x=G x

theorem cutoffIndependence_checked : CutoffIndependence := by
  intro F G K a b hF hG hK htF htG
  exact normalized_fundamental_unique hF hG hK htF htG

/-- Actual frame derivative, with the phase and rotations fixed by UVKernelData. -/
def RawFrameDerivative : Prop :=
  ∀ (d : UVKernelData) (xMin cK x : ℝ), UVHypotheses d xMin cK →
    ContinuousOn (fun u => d.r u/u) (Ioi xMin) → xMin<x →
    HasDerivAt d.rawFrame
      (d.rawGenerator x*d.rawFrame x-d.rawFrame x*(d.KoscRot x+d.KremRot x)) x

theorem rawFrameDerivative_checked : RawFrameDerivative := by
  intro d xMin cK x h hc hx
  exact uv_rawFrame_hasDerivAt h hc hx

/-- Finite continuation follows from the original Hamiltonian coefficient. -/
def FiniteContinuation : Prop :=
  ∀ (F K : ℝ → Mat4) (ell c a b : ℝ), ell<c → c≤a → a<b →
    ContinuousOn K (Ioi ell) →
    (∀ x>ell,(K x).transpose*omega4+omega4*K x=0) →
    (∀ x>a,HasDerivAt F (K x*F x) x) →
    (∀ x>a,IsPaperSymplectic (F x)) →
    ∃ E : ℝ → Mat4, (∀ x>c,HasDerivAt E (K x*E x) x) ∧
      (∀ x>c,IsPaperSymplectic (E x)) ∧ (∀ x>a,E x=F x)

theorem finiteContinuation_checked : FiniteContinuation := by
  intro F K ell c a b hlc hca hab hc hK hF hs
  exact hamiltonian_fundamental_extend hlc hca hab hc hK hF hs

/-- A fixed environment and actual dilation noise, including singular strata. -/
def NoiseAmplitudeContinuity : Prop :=
  ∀ S T : Mat4, ∀ VE : Mat2, ∀ M : ℝ,
    IsPaperSymplectic S → IsPaperSymplectic T → VE.PosSemidef →
    |Matrix.det (systemBlock S)|≤M → |Matrix.det (systemBlock T)|≤M →
    |Real.sqrt (Matrix.det (msChannelNoise (environmentBlock T) VE))-
      Real.sqrt (Matrix.det (msChannelNoise (environmentBlock S) VE))| ≤
      Real.sqrt (Matrix.det VE)* |Matrix.det (systemBlock T)-Matrix.det (systemBlock S)|

theorem noiseAmplitudeContinuity_checked : NoiseAmplitudeContinuity := by
  intro S T VE M hS hT hE hA hB
  exact (paper_dilation_noise_difference_bounds hS hT hE hA hB).2

/-- Independent positive-scale state specification for free-vacuum preparation.
The physical-frame covariance is built from the constructed raw solution W. -/
def PositiveScaleVacuum : Prop :=
  ∀ (d : UVKernelData) (xMin cK a : ℝ),
    UVHypotheses d xMin cK → xMin≤a →
    (∀ x∈Ici a,‖d.P x‖≤(1/2:ℝ)) →
    AEStronglyMeasurable d.KremRot (volume.restrict (Ici a)) →
    AEStronglyMeasurable (fun x => nearIdentityGenerator (d.P x) (d.KoscRot x) (d.KremRot x))
      (volume.restrict (Ici a)) →
    ContinuousOn d.KoscRot (Ioi xMin) →
    ContinuousOn (fun x => nearIdentityGenerator (d.P x) (d.KoscRot x) (d.KremRot x)) (Ioi a) →
    (∀ x>a,(d.KoscRot x+d.KremRot x).transpose*omega4+omega4*(d.KoscRot x+d.KremRot x)=0) →
    ContinuousOn (fun u => d.r u/u) (Ioi xMin) →
    ContinuousOn d.rawGenerator (Ioi 0) →
    (∀ x>0,(d.rawGenerator x).transpose*omega4+omega4*d.rawGenerator x=0) →
    ∀ x>0, ∃ c : ℝ, ∃ W : ℝ → Mat4, 0<c ∧ c<x ∧
      (∀ u>c,HasDerivAt W (d.rawGenerator u*W u) u) ∧
      (∀ u>c,IsPaperSymplectic (W u)) ∧
      (covariance4Uncertainty ((1/2:ℝ) • (W x*(W x).transpose))).PosSemidef ∧
      (∃ C b : ℝ, 0≤C ∧ x<b ∧
        (∀ t≥b,‖fundamentalFlow W x t*((1/2:ℝ) • (1:Mat4))*(fundamentalFlow W x t).transpose-
          (1/2:ℝ) • (W x*(W x).transpose)‖≤C*d.epsUV t) ∧
        Tendsto (fun t => fundamentalFlow W x t*((1/2:ℝ) • (1:Mat4))*(fundamentalFlow W x t).transpose)
          atTop (𝓝 ((1/2:ℝ) • (W x*(W x).transpose))))

theorem positiveScaleVacuum_checked : PositiveScaleVacuum := by
  intro d xMin cK a h ha hsmall hr hm hco hcL hK hTheta hcRaw hRaw x hx
  have hIn : ∀ t≥xMin,‖((1/2:ℝ) • (1:Mat4))-(1/2:ℝ) • (1:Mat4)‖≤(0:ℝ) := by
    intros; simp
  obtain ⟨c,W,hc0,hcx,_hca,hd,hs,_htail,hQ,hb⟩ :=
    uv_canonical_raw_state_positive_scale h ha hsmall hr hm hco hcL hK hTheta hcRaw hRaw
      (fun _ => (1/2:ℝ) • (1:Mat4)) (fun _ => 0) hIn tendsto_const_nhds x hx
  refine ⟨c,W,hc0,hcx,hd,hs,hQ,?_⟩
  simpa only [add_zero, symplecticVacuumCovariance] using hb

end Mukanov.PaperSpecV8

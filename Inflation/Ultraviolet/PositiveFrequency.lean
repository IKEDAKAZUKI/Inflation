import Inflation.Ultraviolet.NormalizedUniqueness
import Inflation.Ultraviolet.ModeCovariance

/-! Independent Bunch-Davies boundary problem for the general locally-L1
raw UV Hamiltonian. Neither the real fundamental matrix nor its covariance
appears in the boundary predicate. Source B32-B38 and equation 48. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation
open MeasureTheory Set Filter Topology
open scoped Matrix.Norms.L2Operator ComplexOrder

theorem ac_continuousLinearMap_comp {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → E} {a b : ℝ} (hf : AbsolutelyContinuousOnInterval f a b)
    (L : E →L[ℝ] F) : AbsolutelyContinuousOnInterval (fun x => L (f x)) a b := by
  apply ac_comp_dist_bound hf L (norm_nonneg L)
  intro u v
  simpa only [dist_eq_norm,← map_sub] using L.le_opNorm (u-v)

/-- Local absolute continuity on the physical positive half-line. -/
def LocallyACPositiveModes (M : ℝ → PositiveModes) : Prop :=
  ∀ b c : ℝ,0<b → 0<c → AbsolutelyContinuousOnInterval M b c

/-- The raw ODE and the dressed positive-frequency condition are independent
of any proposed normalized fundamental solution or limiting covariance. -/
def GeneralUVPositiveFrequencyBoundary (d : UVKernelData) (M : ℝ → PositiveModes) : Prop :=
  LocallyACPositiveModes M ∧
  (∀ᵐ x,0<x → HasDerivAt M (complexify4 (d.rawGenerator x)*M x) x) ∧
  Tendsto (fun x => complexify4 ((d.rawFrame x)⁻¹)*M x) atTop (𝓝 positiveFrequencyFrame)

theorem general_positiveFrequency_exists (d : UVKernelData) {W : ℝ → Mat4}
    (hW : LocallyACMatrixOnIoi W 0)
    (hdW : ∀ᵐ x,0<x → HasDerivAt W (d.rawGenerator x*W x) x)
    (htW : Tendsto (fun x => (d.rawFrame x)⁻¹*W x) atTop (𝓝 (1:Mat4))) :
    GeneralUVPositiveFrequencyBoundary d (fun x => complexify4 (W x)*positiveFrequencyFrame) := by
  refine ⟨?_,?_,?_⟩
  · intro b c hb hc
    exact ac_continuousLinearMap_comp (hW b c hb hc) modesOfRealCLM
  · filter_upwards [hdW] with x hx
    intro hx0
    have hd := modesOfRealCLM.hasFDerivAt.comp_hasDerivAt x (hx hx0)
    simpa only [Function.comp_def,modesOfRealCLM_apply,complexify4_mul,Matrix.mul_assoc] using hd
  · have ht := (modesOfRealCLM.continuous.tendsto (1:Mat4)).comp htW
    simpa only [Function.comp_def,modesOfRealCLM_apply,complexify4_one,Matrix.one_mul,
      complexify4_mul,Matrix.mul_assoc] using ht

/-- Realify an arbitrary independent candidate. Both local AC and the a.e.
ODE are transported by a bounded real-linear map. -/
theorem general_positiveFrequency_realified (d : UVKernelData) {M : ℝ → PositiveModes}
    (hM : GeneralUVPositiveFrequencyBoundary d M) :
    LocallyACMatrixOnIoi (fun x => modeRealification (M x)) 0 ∧
    (∀ᵐ x,0<x → HasDerivAt (fun t => modeRealification (M t))
      (d.rawGenerator x*modeRealification (M x)) x) ∧
    Tendsto (fun x => (d.rawFrame x)⁻¹*modeRealification (M x)) atTop (𝓝 (1:Mat4)) := by
  refine ⟨?_,?_,?_⟩
  · intro b c hb hc
    exact ac_continuousLinearMap_comp (hM.1 b c hb hc) modeRealificationCLM
  · filter_upwards [hM.2.1] with x hx
    intro hx0
    have hd := modeRealificationCLM.hasFDerivAt.comp_hasDerivAt x (hx hx0)
    simpa only [Function.comp_def,modeRealificationCLM_apply,modeRealification_mul] using hd
  · have ht := (modeRealificationCLM.continuous.tendsto positiveFrequencyFrame).comp hM.2.2
    simpa only [Function.comp_def,modeRealificationCLM_apply,modeRealification_mul,modeRealification_frame] using ht

/-- The same independent boundary problem is unique for arbitrary profiles r.
The covariance identification is a conclusion, never a supplied assumption. -/
theorem general_positiveFrequency_unique (d : UVKernelData) {W : ℝ → Mat4}
    (hW : LocallyACMatrixOnIoi W 0)
    (hdW : ∀ᵐ x,0<x → HasDerivAt W (d.rawGenerator x*W x) x)
    (hHam : ∀ᵐ x,0<x → (d.rawGenerator x).transpose*omega4+omega4*d.rawGenerator x=0)
    (htW : Tendsto (fun x => (d.rawFrame x)⁻¹*W x) atTop (𝓝 (1:Mat4)))
    {M : ℝ → PositiveModes} (hM : GeneralUVPositiveFrequencyBoundary d M) :
    ∀ x>0,M x=complexify4 (W x)*positiveFrequencyFrame ∧
      modeCovariance (M x)=symplecticVacuumCovariance (W x) := by
  obtain ⟨hR,hdR,htR⟩ := general_positiveFrequency_realified d hM
  have he := uv_L1_normalized_global_unique d hW hR hdW hdR hHam htW htR
  intro x hx
  have hMreal : M x=complexify4 (W x)*positiveFrequencyFrame := by
    rw [he x hx,modes_reconstruct]
  exact ⟨hMreal,by rw [hMreal,positiveFrequency_covariance]⟩

/-- Uniqueness holds on the positive physical domain, with no artificial
condition imposed at x=0 or at negative scale. -/
theorem general_positiveFrequency_unique_on_domain (d : UVKernelData)
    (hHam : ∀ᵐ x,0<x → (d.rawGenerator x).transpose*omega4+omega4*d.rawGenerator x=0)
    {M N : ℝ → PositiveModes}
    (hM : GeneralUVPositiveFrequencyBoundary d M)
    (hN : GeneralUVPositiveFrequencyBoundary d N) :
    ∀ x>0,M x=N x := by
  have hR := general_positiveFrequency_realified d hM
  have hS := general_positiveFrequency_realified d hN
  have he := uv_L1_normalized_global_unique d hR.1 hS.1 hR.2.1 hS.2.1 hHam hR.2.2 hS.2.2
  intro x hx
  calc
    M x = complexify4 (modeRealification (M x))*positiveFrequencyFrame := (modes_reconstruct _).symm
    _ = complexify4 (modeRealification (N x))*positiveFrequencyFrame := by rw [he x hx]
    _ = N x := modes_reconstruct _

/-- Equation 48 is exact transport of the same independently characterized modes. -/
theorem general_positiveFrequency_exact_transport (d : UVKernelData) {W : ℝ → Mat4}
    (hW : LocallyACMatrixOnIoi W 0)
    (hdW : ∀ᵐ x,0<x → HasDerivAt W (d.rawGenerator x*W x) x)
    (hSym : ∀ x>0,IsPaperSymplectic (W x))
    (hHam : ∀ᵐ x,0<x → (d.rawGenerator x).transpose*omega4+omega4*d.rawGenerator x=0)
    (htW : Tendsto (fun x => (d.rawFrame x)⁻¹*W x) atTop (𝓝 (1:Mat4)))
    {M : ℝ → PositiveModes} (hM : GeneralUVPositiveFrequencyBoundary d M)
    {x t : ℝ} (hx : 0<x) (ht : 0<t) :
    complexify4 (fundamentalFlow W x t)*M t=M x := by
  rw [(general_positiveFrequency_unique d hW hdW hHam htW hM t ht).1,
    (general_positiveFrequency_unique d hW hdW hHam htW hM x hx).1]
  rw [← Matrix.mul_assoc,← complexify4_mul]
  unfold fundamentalFlow
  rw [Matrix.mul_assoc,paperSymplectic_inv_mul (hSym t ht),Matrix.mul_one]

end Inflation

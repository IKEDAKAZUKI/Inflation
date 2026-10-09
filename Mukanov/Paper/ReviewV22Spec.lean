import Mukanov.Analysis.SharpOscillatory
import Mukanov.Persistent.UniformUV

/-! Independent source contracts: the literal complex-power oscillatory
integrand, and one globally normalized family with common state/channel
cutoffs on positive compact final-time intervals. Common analytic envelopes
are explicit source hypotheses, never inferred from pointwise convergence. -/
namespace Mukanov.PaperSpecV22
open MeasureTheory Set Filter Topology
open scoped Matrix.Norms.L2Operator

/-- This specification spells out the source kernel rather than defining
its tail to equal the desired boundary expression. Both frequency signs and
the principal complex power are included in the quantified statement. -/
def OriginalSharpOscillatoryTail : Prop := ∀ ω β B X : ℝ,
  |ω|=2 → |β|≤B → 0<X → ∃ v : ℂ,
    Tendsto (fun R => ∫ t in X..R,
      Complex.exp (((ω*t : ℝ):ℂ)*Complex.I)*(t:ℂ)^((β:ℂ)*Complex.I-1))
      atTop (𝓝 v) ∧
    ‖v+Complex.exp (((ω*X : ℝ):ℂ)*Complex.I)*(X:ℂ)^((β:ℂ)*Complex.I-1)/
      ((ω:ℂ)*Complex.I)‖ ≤ (B+1)*(B+4)/(8*X^2)

theorem originalSharpOscillatoryTail_checked : OriginalSharpOscillatoryTail := by
  intro ω β B X hω hβ hX
  obtain ⟨hi,hb⟩ := uvSourceOsc_tail_uniform_bound ω β B hω hβ hX
  refine ⟨improperIntegralAtTop (uvSourceOscKernel ω β) X,?_,hb⟩
  exact hasImproperIntegralAtTop_improperIntegralAtTop hi

/-- The coefficient is only integrable, and its finite-time propagation
bound is a conclusion rather than an independent supplied propagator norm. -/
def FiniteRawL1Propagation : Prop := ∀ (K W : ℝ → Mat4) (l b x M : ℝ),
  x∈Icc l b → IntegrableOn K (Icc l b) → (∫ t in Icc l b, ‖K t‖)≤M →
  AbsolutelyContinuousOnInterval W b x →
  (∀ᵐ t, t∈Icc l b → HasDerivAt W (K t*W t) t) →
  (∀ᵐ t, t∈Icc l b → (K t).transpose*omega4+omega4*K t=0) →
  IsPaperSymplectic (W b) → ‖W x‖≤Real.exp M*‖W b‖

theorem finiteRawL1Propagation_checked : FiniteRawL1Propagation := by
  intro K W l b x M hx hi hm hac hd hh hs
  exact ac_hamiltonian_interval_norm_bound hx hi hm hac hd hh hs

/-- The source's covariance and channel invariants are spelled out below
and share the same W and the same preparation cutoff. The arbitrary index
set includes compact parameter families under the displayed common-envelope
hypotheses; no compactness-only uniform convergence principle is assumed. -/
def OriginalUniformStateChannel : Prop := ∀ (ι : Type) (d : ι → UVKernelData)
  (xMin cK E : ℝ) (η eps : ℝ → ℝ) (Sigma : ι → ℝ → Mat4) (VE : ι → Mat2),
  0≤cK → 0≤E → (∀ i, UVHypotheses (d i) xMin cK) →
  Tendsto η atTop (𝓝 (0:ℝ)) → (∀ i t, xMin≤t → (d i).epsUV t≤η t) →
  (∀ i, LocallyIntegrableOn (d i).rawGenerator (Ioi (0:ℝ)) volume) →
  (∀ i, ∀ᵐ t, 0<t → ((d i).rawGenerator t).transpose*omega4+omega4*(d i).rawGenerator t=0) →
  (∀ l>0, ∀ b≥l, ∃ M≥0, ∀ i, (∫ t in Icc l b, ‖(d i).rawGenerator t‖)≤M) →
  (∀ i t, xMin≤t → ‖Sigma i t-(1/2:ℝ) • (1:Mat4)‖≤eps t) →
  Tendsto eps atTop (𝓝 (0:ℝ)) → (∀ i, (VE i).PosSemidef) → (∀ i, Matrix.det (VE i)≤E) →
  ∃ W : ι → ℝ → Mat4,
    (∀ i, LocallyACMatrixOnIoi (W i) 0 ∧
      (∀ᵐ t, 0<t → HasDerivAt (W i) ((d i).rawGenerator t*W i t) t) ∧
      (∀ t>0, IsPaperSymplectic (W i t)) ∧
      Tendsto (fun t => ((d i).rawFrame t)⁻¹*W i t) atTop (𝓝 (1:Mat4))) ∧
    (∀ l r : ℝ, 0<l → l≤r → ∃ C Cσ b : ℝ, 0≤C ∧ 0≤Cσ ∧ 0<b ∧
      (∀ i x, x∈Icc l r → ∀ t≥b,
        ‖fundamentalFlow (W i) x t*Sigma i t*(fundamentalFlow (W i) x t).transpose-
          symplecticVacuumCovariance (W i x)‖≤Cσ*(η t+eps t) ∧
        |flowResponse (W i) x (periodShift (d i).rInf t)-flowResponse (W i) x t|+
        |Matrix.det (flowNoise (W i) (VE i) x (periodShift (d i).rInf t))-
          Matrix.det (flowNoise (W i) (VE i) x t)|≤C*η t) ∧
      (∀ δ>0, ∃ T≥b, ∀ i x, x∈Icc l r → ∀ t≥T,
        ‖fundamentalFlow (W i) x t*Sigma i t*(fundamentalFlow (W i) x t).transpose-
          symplecticVacuumCovariance (W i x)‖<δ ∧
        |flowResponse (W i) x (periodShift (d i).rInf t)-flowResponse (W i) x t|+
        |Matrix.det (flowNoise (W i) (VE i) x (periodShift (d i).rInf t))-
          Matrix.det (flowNoise (W i) (VE i) x t)|<δ))

theorem originalUniformStateChannel_checked : OriginalUniformStateChannel := by
  intro ι d xMin cK E η eps Sigma VE hc hE h hη hdom hRaw hG hFinite hIn heps hVE hDet
  have hcore i t (ht : xMin≤t) : (d i).epsOsc t+(d i).epsRem t≤η t :=
    (le_add_of_nonneg_right ((h i).epsTurn_nonneg t ht)).trans (hdom i t ht)
  obtain ⟨W,hSol,hState⟩ := uv_uniform_L1_state d hc h η hη hcore hRaw hG hFinite Sigma eps hIn heps
  have hChannel := uv_uniform_L1_channels d hc hE h η hη hdom hRaw hG hFinite VE hVE hDet W hSol
  refine ⟨W,hSol,?_⟩
  intro l r hl hlr
  obtain ⟨CS,bS,hCS,hbS,hS,hSlim⟩ := hState l r hl hlr
  obtain ⟨CC,bC,hCC,hbC,hC,hClim⟩ := hChannel l r hl hlr
  refine ⟨CC,CS,max bS bC,hCC,hCS,hbS.trans_le (le_max_left bS bC),?_,?_⟩
  · intro i x hx t ht
    exact ⟨hS i x hx t ((le_max_left bS bC).trans ht),hC i x hx t ((le_max_right bS bC).trans ht)⟩
  · intro δ hδ
    obtain ⟨TS,hTS,hS0⟩ := hSlim δ hδ
    obtain ⟨TC,hTC,hC0⟩ := hClim δ hδ
    refine ⟨max TS TC,max_le_max hTS hTC,?_⟩
    intro i x hx t ht
    exact ⟨hS0 i x hx t ((le_max_left TS TC).trans ht),hC0 i x hx t ((le_max_right TS TC).trans ht)⟩

end Mukanov.PaperSpecV22

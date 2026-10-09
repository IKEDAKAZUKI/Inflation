import Mukanov.Paper.ConcreteUniformRetainedMS
import Mukanov.MS.UniformLogMass
import Mukanov.Bosonic.TMSVMoments

/-! Independent v23 acceptance contracts. The physical family takes bounded
raw parameters, not abstract UV/propagator/error certificates. The operator
contract states the input TMSV as an infinite Hilbert series with unnormalized
finite truncations. It does NOT identify an unconstructed channel with a matrix. -/
namespace Mukanov.PaperSpecV23
open Set Filter Topology MeasureTheory InnerProductSpace Bosonic
open scoped Matrix.Norms.L2Operator ComplexOrder

/-- The proposed explicit finite coefficient mass, for the original raw
matrix and source mass convention, including its nonnegativity. -/
def OriginalMSLogMass : Prop := ∀ r bare R M l b : ℝ,
  0≤R → 0≤M → |r|≤R → |bare|≤M → 0<l → l≤b →
  0≤(b-l)+(1+R)*Real.log (b/l)+(M^2+R^2)*(1/l-1/b) ∧
  (∫ t in Icc l b,‖msGenerator t r (bare^2+r^2)‖)≤
    (b-l)+(1+R)*Real.log (b/l)+(M^2+R^2)*(1/l-1/b)

theorem originalMSLogMass_checked : OriginalMSLogMass := by
  intro r bare R M l b hR hM hr hm hl hlb
  have hB : 0≤M^2+R^2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  exact ⟨ms_log_mass_nonneg hR hB hl hlb,
    ms_raw_uniform_log_mass hR hB hr (ms_physical_mass_bound hR hM hr hm) hl hlb⟩

/-- Concrete source coefficients, independent positive-frequency modes,
state and retained-noise bounds all refer to the SAME constructed global W.
No positive uniform lower bound on |r| is added to the source assumptions. -/
def OriginalConcreteMSFamily : Prop := ∀ (ι : Type) (r bare xStar : ι → ℝ)
  (ell R M E : ℝ) (Sigma : ι → ℝ → Mat4) (eps : ℝ → ℝ) (VE : ι → Mat2),
  0<ell → 0≤R → 0≤M → 0≤E → (∀ i,r i≠0) → (∀ i,|r i|≤R) →
  (∀ i,|bare i|≤M) → (∀ i,ell≤xStar i) →
  (∀ i t,ell≤t → ‖Sigma i t-(1/2:ℝ) • (1:Mat4)‖≤eps t) →
  Tendsto eps atTop (𝓝 (0:ℝ)) → (∀ i,(VE i).PosSemidef) → (∀ i,Matrix.det (VE i)≤E) →
  ∃ W : ι → ℝ → Mat4, ∃ N : ι → ℝ → PositiveModes,
    (∀ i,LocallyACMatrixOnIoi (W i) 0 ∧
      (∀ᵐ t,0<t → HasDerivAt (W i) (msGenerator t (r i) ((bare i)^2+(r i)^2)*W i t) t) ∧
      (∀ t>0,IsPaperSymplectic (W i t)) ∧
      Tendsto (fun t=>((msUVData (r i) ((bare i)^2+(r i)^2) (xStar i) ell).rawFrame t)⁻¹*W i t)
        atTop (𝓝 (1:Mat4))) ∧
    (∀ i,RawPositiveFrequencyBoundary (r i) ((bare i)^2+(r i)^2) (xStar i) ell 0 (N i)) ∧
    (∀ i x,0<x → modeCovariance (N i x)=symplecticVacuumCovariance (W i x)) ∧
    (∀ i x,0<x → ∀ t>0,fundamentalFlow (W i) x t*modeCovariance (N i t)*
      (fundamentalFlow (W i) x t).transpose=modeCovariance (N i x)) ∧
    (∀ i x,0<x → ∀ t>0,
      (msGaussianCPMatrix (systemBlock (fundamentalFlow (W i) x t))
        (environmentBlock (fundamentalFlow (W i) x t)) (modeEnvironment (N i) t)).PosSemidef) ∧
    (∀ l u : ℝ,0<l → l≤u → ∃ C Cσ b : ℝ,0≤C ∧ 0≤Cσ ∧ 0<b ∧
      (∀ i x,x∈Icc l u → ∀ t≥b,
        ‖fundamentalFlow (W i) x t*Sigma i t*(fundamentalFlow (W i) x t).transpose-
          modeCovariance (N i x)‖≤Cσ*(msUniformError R (M^2+R^2)/t+eps t) ∧
        |flowResponse (W i) x (periodShift (r i) t)-flowResponse (W i) x t|+
        |Matrix.det (flowNoise (W i) (VE i) x (periodShift (r i) t))-
          Matrix.det (flowNoise (W i) (VE i) x t)|≤C*(msUniformError R (M^2+R^2)/t)) ∧
      (∀ δ>0,∃ T≥b,∀ i x,x∈Icc l u → ∀ t≥T,
        ‖fundamentalFlow (W i) x t*Sigma i t*(fundamentalFlow (W i) x t).transpose-
          modeCovariance (N i x)‖<δ ∧
        |flowResponse (W i) x (periodShift (r i) t)-flowResponse (W i) x t|+
        |Matrix.det (flowNoise (W i) (VE i) x (periodShift (r i) t))-
          Matrix.det (flowNoise (W i) (VE i) x t)|<δ)) ∧
    (∀ l u : ℝ,0<l → l≤u → ∃ K C Mt b : ℝ,0≤K ∧ 0≤C ∧ 0≤Mt ∧ 0<b ∧
      let Q := 1/2+K^2/b^2
      let A := msUniformError R (M^2+R^2)
      (∀ i t,b≤t → 0≤ modeEnvironmentNu (N i) t-1/2 ∧ modeEnvironmentNu (N i) t-1/2≤K^2/t^2) ∧
      (∀ i x,x∈Icc l u → ∀ t≥b,
        |flowResponse (W i) x (periodShift (r i) t)-flowResponse (W i) x t|≤C*A/t ∧
        modeEnvironmentPeriodError (N i) (r i) t≤2*K^2/t^2 ∧
        |modeEnvironmentNoiseY (W i) (N i) x (periodShift (r i) t)-modeEnvironmentNoiseY (W i) (N i) x t|≤
          Q*C*A/t+2*(1+Mt)*K^2/t^2 ∧
        |Matrix.det (flowNoise (W i) (modeEnvironment (N i) (periodShift (r i) t)) x (periodShift (r i) t))-
          Matrix.det (flowNoise (W i) (modeEnvironment (N i) t) x t)|≤
          2*Q^2*(1+Mt)*C*A/t+4*Q*(1+Mt)^2*K^2/t^2))

theorem originalConcreteMSFamily_checked : OriginalConcreteMSFamily := by
  intro ι r bare xStar ell R M E Sigma eps VE he hR hM hE hr0 hr hm hs hIn heps hVE hDet
  obtain ⟨W,N,hSol,hN,hcov,htransport,hCP,hState,hRet⟩ :=
    ms_physical_uniform_same_BD ι r bare xStar ell R M E he hR hM hE hr0 hr hm hs
      Sigma eps VE hIn heps hVE hDet
  refine ⟨W,N,hSol,hN,hcov,htransport,hCP,?_,?_⟩
  · intro l u hl hlu
    obtain ⟨C,Cσ,b,hC,hCσ,hb,hbound,hlim⟩ := hState l u hl hlu
    refine ⟨C,Cσ,b,hC,hCσ,hb,?_,?_⟩
    · intro i x hx t ht
      rw [hcov i x (hl.trans_le hx.1)]
      exact hbound i x hx t ht
    · intro δ hδ
      obtain ⟨T,hT,hlim0⟩ := hlim δ hδ
      refine ⟨T,hT,?_⟩
      intro i x hx t ht
      rw [hcov i x (hl.trans_le hx.1)]
      exact hlim0 i x hx t ht
  · intro l u hl hlu
    obtain ⟨K,C,Mt,b,hK,hC,hMt,hb,hnu,hrates⟩ := hRet l u hl hlu
    have henv i t (ht : 0<t) : modeEnvironment (N i) t=retainedBDEnvironment (W i) t := by
      unfold modeEnvironment retainedBDEnvironment
      rw [hcov i t ht]
    have hnuEq i t (ht : 0<t) : modeEnvironmentNu (N i) t=retainedBDNu (W i) t := by
      unfold modeEnvironmentNu retainedBDNu
      rw [henv i t ht]
    refine ⟨K,C,Mt,b,hK,hC,hMt,hb,?_,?_⟩
    · intro i t ht
      rw [hnuEq i t (hb.trans_le ht)]
      exact hnu i t ht
    · intro i x hx t ht
      have ht0 := hb.trans_le ht
      have hs0 := ht0.trans_le (periodShift_ge (hr0 i) ht0.le)
      simpa only [modeEnvironmentPeriodError,retainedEnvironmentPeriodError,
        modeEnvironmentNoiseY,retainedFlowY,retainedFlowNoise,
        henv i t ht0,henv i (periodShift (r i) t) hs0,
        hnuEq i t ht0,hnuEq i (periodShift (r i) t) hs0] using hrates i x hx t ht

/-- Infinite Schmidt vector, ACTUAL rank-one operator, reference PT relation,
weighted domains and unnormalized finite-rank truncations of that same vector.
This is the input theorem, not the manuscript's unproved channel-output claim. -/
def OriginalTMSVInput : Prop := ∀ n : ℝ,0<n →
  let lam := Real.sqrt (n/(n+1))
  let c := fun k : ℕ=>Real.sqrt (1-lam^2)*lam^k
  let psi : FockSpace (ℕ × ℕ) := ∑' k,(c k : ℂ) • ket (k,k)
  let rho := rankOne ℂ psi psi
  ‖psi‖=1 ∧ 0≤rho ∧ IsFockTraceClass rho ∧ fockTrace rho=1 ∧ fockTraceNorm rho=1 ∧
  HasFockNumberMoment rho true n ∧ HasFockNumberMoment rho false n ∧
  ∃ pt : FockOperator (ℕ × ℕ),HasReferencePartialTranspose rho pt ∧ IsSelfAdjoint pt ∧
    IsFockTraceClass pt ∧ fockTrace pt=1 ∧ ¬ 0≤pt ∧
    fockTraceNorm pt=(1+lam)/(1-lam) ∧ 0<Real.log (fockTraceNorm pt) ∧
    Summable (fun p : ℕ × ℕ=>(p.1+1:ℝ)^2*(p.2+1:ℝ)^2*
      (inner ℂ (ket p) (CFC.abs pt (ket p))).re) ∧
    (∀ K : ℕ,
      let psiK := ∑ k∈Finset.range K,(c k : ℂ) • ket (k,k)
      let rhoK := rankOne ℂ psiK psiK
      fockTrace rhoK=((1-lam^(2*K):ℝ):ℂ) ∧
      ∃ ptK : FockOperator (ℕ × ℕ),HasReferencePartialTranspose rhoK ptK ∧
        IsFockTraceClass ptK ∧ IsFockTraceClass (pt-ptK) ∧
        fockTraceNorm (pt-ptK)=((1+lam)/(1-lam))*(2*lam^K-lam^(2*K)) ∧
        fockTraceNorm (pt-ptK)≤2*((1+lam)/(1-lam))*lam^K)

theorem originalTMSVInput_checked : OriginalTMSVInput := by
  intro n hn
  obtain ⟨h0,h1⟩ := tmsv_parameter_range hn
  have hc := (tmsv_coefficient_sum h0.le h1).summable
  have hcn := tmsv_coefficient_nonneg h0.le
  obtain ⟨hnorm,hpos,htrace,hrhonorm⟩ := tmsv_state_normalized h0.le h1
  obtain ⟨hpt,hrhoTC,hptTC,hptnorm⟩ := tmsv_partial_transpose_trace_norm h0.le h1
  obtain ⟨hsa,_,hpttrace⟩ := tmsv_PT_selfadjoint_trace h0.le h1
  have hnum := source_tmsv_both_number_moments n hn
  refine ⟨hnorm,hpos,hrhoTC,htrace,hrhonorm,hnum.1,hnum.2,
    schmidtPartialTranspose (tmsvCoefficient (tmsvParameter n)),hpt,hsa,hptTC,hpttrace,
    tmsv_PT_not_positive h0 h1,hptnorm,tmsv_input_log_negativity_positive h0 h1,
    tmsv_PT_weighted_absolute_moment h0.le h1,?_⟩
  intro K
  change fockTrace (rankOne ℂ _ _)=_ ∧ _
  have hcut := schmidt_truncation_vector (tmsvCoefficient (tmsvParameter n)) K
  dsimp only [tmsvCoefficient,tmsvParameter] at hcut
  rw [← hcut]
  refine ⟨tmsv_truncation_trace h0.le h1 K,
    schmidtPartialTranspose (truncateSchmidt (tmsvCoefficient (tmsvParameter n)) K),
    schmidt_partial_transpose_correct _ (truncate_schmidt_summable _ _)
      (truncate_schmidt_nonneg _ hcn K),
    (schmidt_partial_transpose_trace_class _ (truncate_schmidt_summable _ _)
      (truncate_schmidt_nonneg _ hcn K)).1,?_⟩
  exact tmsv_partial_transpose_truncation_exact h0.le h1 K

/-- An independently written dimension obstruction in the actual Fock model. -/
def NoGlobalBoundedPT : Prop := ¬∃C : ℝ,∀rho pt : FockOperator (ℕ × ℕ),
  0≤rho → IsFockTraceClass rho → fockTrace rho=1 → HasReferencePartialTranspose rho pt →
  IsFockTraceClass pt → fockTraceNorm pt≤C*fockTraceNorm rho

theorem noGlobalBoundedPT_checked : NoGlobalBoundedPT := no_uniform_partial_transpose_trace_bound

end Mukanov.PaperSpecV23

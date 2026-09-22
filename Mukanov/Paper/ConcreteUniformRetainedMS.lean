import Mukanov.Paper.ConcreteUniformMS
import Mukanov.Persistent.UniformRetainedEnvironment

/-! The concrete bounded physical MS family, independent BD modes and the
preparation-dependent retained entropy marginal are exported on ONE solution.
No envelope, solution norm, covariance limit or period difference is an input. -/
namespace Mukanov
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder

/-- Raw source equation, original positive domain and normalized boundary. -/
def NormalizedPhysicalMSFamily {ι : Type*} (r bare xStar : ι → ℝ) (ell : ℝ)
    (W : ι → ℝ → Mat4) : Prop := ∀ i,
  LocallyACMatrixOnIoi (W i) 0 ∧
  (∀ᵐ t,0<t → HasDerivAt (W i) (msGenerator t (r i) ((bare i)^2+(r i)^2)*W i t) t) ∧
  (∀ t>0,IsPaperSymplectic (W i t)) ∧
  Tendsto (fun t=>((msUVData (r i) ((bare i)^2+(r i)^2) (xStar i) ell).rawFrame t)⁻¹*W i t)
    atTop (𝓝 (1:Mat4))

/-- Common state and fixed-environment estimates; the environment matrix in
this predicate is fixed in preparation time. The retained one is below. -/
def UniformPhysicalMSStateChannel {ι : Type*} (r : ι → ℝ) (A : ℝ)
    (W Sigma : ι → ℝ → Mat4) (eps : ℝ → ℝ) (VE : ι → Mat2) : Prop :=
  ∀ l u : ℝ,0<l → l≤u → ∃ C Cσ b : ℝ,0≤C ∧ 0≤Cσ ∧ 0<b ∧
    (∀ i x,x∈Icc l u → ∀ t≥b,
      ‖fundamentalFlow (W i) x t*Sigma i t*(fundamentalFlow (W i) x t).transpose-
        symplecticVacuumCovariance (W i x)‖≤Cσ*(A/t+eps t) ∧
      |flowResponse (W i) x (periodShift (r i) t)-flowResponse (W i) x t|+
      |Matrix.det (flowNoise (W i) (VE i) x (periodShift (r i) t))-
        Matrix.det (flowNoise (W i) (VE i) x t)|≤C*(A/t)) ∧
    (∀ δ>0,∃ T≥b,∀ i x,x∈Icc l u → ∀ t≥T,
      ‖fundamentalFlow (W i) x t*Sigma i t*(fundamentalFlow (W i) x t).transpose-
        symplecticVacuumCovariance (W i x)‖<δ ∧
      |flowResponse (W i) x (periodShift (r i) t)-flowResponse (W i) x t|+
      |Matrix.det (flowNoise (W i) (VE i) x (periodShift (r i) t))-
        Matrix.det (flowNoise (W i) (VE i) x t)|<δ)

/-- Both time-varying retained-noise invariants retain the quadratic
preparation error. The period is NOT required to be uniformly bounded. -/
def UniformPhysicalMSRetained {ι : Type*} (r : ι → ℝ) (A : ℝ)
    (W : ι → ℝ → Mat4) : Prop :=
  ∀ l u : ℝ,0<l → l≤u → ∃ K C M b : ℝ,0≤K ∧ 0≤C ∧ 0≤M ∧ 0<b ∧
    let Q := 1/2+K^2/b^2
    (∀ i t,b≤t → 0≤retainedBDNu (W i) t-1/2 ∧ retainedBDNu (W i) t-1/2≤K^2/t^2) ∧
    (∀ i x,x∈Icc l u → ∀ t≥b,
      |flowResponse (W i) x (periodShift (r i) t)-flowResponse (W i) x t|≤C*A/t ∧
      retainedEnvironmentPeriodError (W i) (r i) t≤2*K^2/t^2 ∧
      |retainedFlowY (W i) x (periodShift (r i) t)-retainedFlowY (W i) x t|≤
        Q*C*A/t+2*(1+M)*K^2/t^2 ∧
      |Matrix.det (retainedFlowNoise (W i) x (periodShift (r i) t))-
        Matrix.det (retainedFlowNoise (W i) x t)|≤
        2*Q^2*(1+M)*C*A/t+4*Q*(1+M)^2*K^2/t^2)

/-- Concrete coefficients discharge the formerly generic retained-family
hypotheses. The normalized family W can be supplied by the state theorem. -/
theorem ms_physical_uniform_retained_for_solution {ι : Type*}
    (r bare xStar : ι → ℝ) (ell R M : ℝ) (he : 0<ell) (hR : 0≤R) (hM : 0≤M)
    (hr0 : ∀ i,r i≠0) (hr : ∀ i,|r i|≤R) (hm : ∀ i,|bare i|≤M) (hs : ∀ i,ell≤xStar i)
    (W : ι → ℝ → Mat4) (hSol : NormalizedPhysicalMSFamily r bare xStar ell W) :
    UniformPhysicalMSRetained r (msUniformError R (M^2+R^2)) W := by
  let B := M^2+R^2
  let d i := msUVData (r i) ((bare i)^2+(r i)^2) (xStar i) ell
  have hB : 0≤B := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hmass i : |(bare i)^2+(r i)^2|≤B := ms_physical_mass_bound hR hM (hr i) (hm i)
  have hUV i : UVHypotheses (d i) ell (msUniformMultiplier R B ell) :=
    ms_uniform_uv_hypotheses (hr0 i) he (hs i) hR hB (hr i) (hmass i)
  have hdom : ∀ i t,ell≤t → (d i).epsUV t≤ msUniformError R B/t := by
    intro i t ht
    exact ms_uniform_uv_error hR hB (hr i) (hmass i) he (he.trans_le ht)
  have hRaw i := ms_raw_locally_integrable (r i) ((bare i)^2+(r i)^2) (xStar i) ell
  have hG : ∀ i,∀ᵐ t,0<t → ((d i).rawGenerator t).transpose*omega4+omega4*(d i).rawGenerator t=0 := by
    intro i
    filter_upwards with t ht
    simpa only [d,msUVData_rawGenerator] using msGenerator_hamiltonian t (r i) ((bare i)^2+(r i)^2)
  have hFinite : ∀ l>0,∀ b≥l,∃ J≥0,∀ i,(∫ t in Icc l b,‖(d i).rawGenerator t‖)≤J := by
    intro l hl b hlb
    refine ⟨(b-l)*(1+(1+R)/l+B/l^2),mul_nonneg (sub_nonneg.mpr hlb) (by positivity),?_⟩
    intro i
    simpa only [d,msUVData_rawGenerator] using ms_raw_uniform_mass hR hB (hr i) (hmass i) hl hlb
  have hSol0 : ∀ i,LocallyACMatrixOnIoi (W i) 0 ∧
      (∀ᵐ t,0<t → HasDerivAt (W i) ((d i).rawGenerator t*W i t) t) ∧
      (∀ t>0,IsPaperSymplectic (W i t)) ∧
      Tendsto (fun t=>((d i).rawFrame t)⁻¹*W i t) atTop (𝓝 (1:Mat4)) := by
    simpa only [NormalizedPhysicalMSFamily,d,msUVData_rawGenerator] using hSol
  have hfull := uniform_retained_environment_complete d (ms_uniform_multiplier_nonneg hR hB he)
    (ms_uniform_error_nonneg hR hB) hUV hdom hRaw hG hFinite W hSol0
  have hri : ∀ r m s e : ℝ,(msUVData r m s e).rInf=r := fun _ _ _ _=>rfl
  simpa only [UniformPhysicalMSRetained,d,B,hri] using hfull

/-- State estimates, actual raw BD boundary modes, exact surface transport,
retained covariance-level CP and uniform retained noise share the same W.
No operator-level CPTP/EB claim is made by this finite covariance statement. -/
theorem ms_physical_uniform_same_BD (ι : Type) (r bare xStar : ι → ℝ)
    (ell R M E : ℝ) (he : 0<ell) (hR : 0≤R) (hM : 0≤M) (hE : 0≤E)
    (hr0 : ∀ i,r i≠0) (hr : ∀ i,|r i|≤R) (hm : ∀ i,|bare i|≤M) (hs : ∀ i,ell≤xStar i)
    (Sigma : ι → ℝ → Mat4) (eps : ℝ → ℝ) (VE : ι → Mat2)
    (hIn : ∀ i t,ell≤t → ‖Sigma i t-(1/2:ℝ) • (1:Mat4)‖≤eps t)
    (heps : Tendsto eps atTop (𝓝 (0:ℝ))) (hVE : ∀ i,(VE i).PosSemidef) (hDet : ∀ i,Matrix.det (VE i)≤E) :
    ∃ W : ι → ℝ → Mat4, ∃ N : ι → ℝ → PositiveModes,
      NormalizedPhysicalMSFamily r bare xStar ell W ∧
      (∀ i,RawPositiveFrequencyBoundary (r i) ((bare i)^2+(r i)^2) (xStar i) ell 0 (N i)) ∧
      (∀ i x,0<x → modeCovariance (N i x)=symplecticVacuumCovariance (W i x)) ∧
      (∀ i x,0<x → ∀ t>0,fundamentalFlow (W i) x t*modeCovariance (N i t)*
        (fundamentalFlow (W i) x t).transpose=modeCovariance (N i x)) ∧
      (∀ i x,0<x → ∀ t>0,
        (msGaussianCPMatrix (systemBlock (fundamentalFlow (W i) x t))
          (environmentBlock (fundamentalFlow (W i) x t)) (modeEnvironment (N i) t)).PosSemidef) ∧
      UniformPhysicalMSStateChannel r (msUniformError R (M^2+R^2)) W Sigma eps VE ∧
      UniformPhysicalMSRetained r (msUniformError R (M^2+R^2)) W := by
  classical
  obtain ⟨W,hSol,hState⟩ := ms_physical_uniform_state_channel ι r bare xStar ell R M E
    he hR hM hE hr0 hr hm hs Sigma eps VE hIn heps hVE hDet
  have hRet := ms_physical_uniform_retained_for_solution r bare xStar ell R M he hR hM hr0 hr hm hs W hSol
  have hNex i : ∃ N : ℝ → PositiveModes,
      RawPositiveFrequencyBoundary (r i) ((bare i)^2+(r i)^2) (xStar i) ell 0 N := by
    obtain ⟨_,N,_,_,_,hN,_⟩ := ms_global_boundary_exists (m2:=(bare i)^2+(r i)^2) (hr0 i) he (hs i)
    exact ⟨N,hN⟩
  choose N hN using hNex
  have hcov i := ms_uniform_solution_identifies_BD (hr0 i) he (hs i)
    (hSol i).1 (hSol i).2.1 (hSol i).2.2.2 (hN i)
  refine ⟨W,N,hSol,hN,hcov,?_,?_,hState,hRet⟩
  · intro i x hx t ht
    rw [hcov i t ht,hcov i x hx]
    exact fundamentalFlow_vacuum_covariance_transport ((hSol i).2.2.1 t ht)
  · intro i x hx t ht
    have henv : IsQuantumCovariance (modeEnvironment (N i) t) := by
      unfold modeEnvironment
      rw [hcov i t ht]
      exact quantum_covariance_entropy_marginal (symplecticVacuum_uncertainty ((hSol i).2.2.1 t ht))
    exact ms_gaussian_cp_of_paperSymplectic
      (paperSymplectic_mul ((hSol i).2.2.1 x hx) (paperSymplectic_inverse ((hSol i).2.2.1 t ht))) henv

end Mukanov

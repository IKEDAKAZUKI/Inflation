import Mukanov.Persistent.UniformUV
import Mukanov.Persistent.RetainedEnvironment
import Mukanov.Gaussian.PureEnvironmentTail

/-! Uniform estimates for the actual preparation-dependent entropy marginal.
The common normalized family is the same raw solution supplied to this theorem;
normalization uniqueness, not a free choice of a different W, identifies it. -/
namespace Mukanov
open MeasureTheory Set Filter Topology
open scoped Matrix.Norms.L2Operator ComplexOrder

lemma vacuum_covariance_block_reassembly (S : Mat4) :
    msJointCovariance (block11 (symplecticVacuumCovariance S))
      (block12 (symplecticVacuumCovariance S)) (block22 (symplecticVacuumCovariance S)) =
      symplecticVacuumCovariance S := by
  have hsym : (symplecticVacuumCovariance S).transpose = symplecticVacuumCovariance S := by
    simp [symplecticVacuumCovariance,Matrix.transpose_mul]
  ext i j
  rcases i with ⟨im,iq⟩; rcases j with ⟨jm,jq⟩
  fin_cases im <;> fin_cases jm <;>
    simp only [msJointCovariance,fromBlocks,block11,block12,block22,Matrix.transpose_apply]
  all_goals try rfl
  exact congrFun (congrFun hsym (1,iq)) (0,jq)

/-- The quadratic environment tail is applied to the actual pure joint
vacuum covariance, not to an independently supplied scalar environment. -/
theorem retained_nu_from_pure_covariance_tail {W : ℝ → Mat4} {t K : ℝ}
    (hS : IsPaperSymplectic (W t)) (hK : 0 ≤ K) (ht : 0<t)
    (hV : ‖symplecticVacuumCovariance (W t)-(1/2:ℝ) • (1:Mat4)‖ ≤ K/t) :
    0 ≤ retainedBDNu W t-1/2 ∧ retainedBDNu W t-1/2 ≤ K^2/t^2 := by
  have hE : (retainedBDEnvironment W t).IsSymm := by
    apply Matrix.IsSymm.ext
    intro i j
    have hh := (retainedBDEnvironment_posSemidef W t).isHermitian
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hh i) j
  have hQ := quantum_covariance_entropy_marginal (symplecticVacuum_uncertainty hS)
  have hp := symplecticVacuum_purity hS
  have hh := pure_environment_inverse_square_rate
    (block11 (symplecticVacuumCovariance (W t))) (block12 (symplecticVacuumCovariance (W t)))
    (block22 (symplecticVacuumCovariance (W t))) hE hQ
    (by rwa [vacuum_covariance_block_reassembly]) hK ht
    (by rwa [vacuum_covariance_block_reassembly])
  exact hh

/-- Common canonical tail, identified with any actual normalized raw family.
No bound on the unknown W is assumed or extracted from compactness. -/
theorem uniform_normalized_family_tail {ι : Type*} (d : ι → UVKernelData)
    {ell c A : ℝ} (hc : 0 ≤ c) (hA : 0 ≤ A) (hUV : ∀ i,UVHypotheses (d i) ell c)
    (hdom : ∀ i t,ell ≤ t → (d i).epsOsc t+(d i).epsRem t ≤ A/t)
    (hRaw : ∀ i,LocallyIntegrableOn (d i).rawGenerator (Ioi (0:ℝ)) volume)
    (hG : ∀ i,∀ᵐ t,0<t → ((d i).rawGenerator t).transpose*omega4+omega4*(d i).rawGenerator t=0)
    (W : ι → ℝ → Mat4)
    (hSol : ∀ i,LocallyACMatrixOnIoi (W i) 0 ∧
      (∀ᵐ t,0<t → HasDerivAt (W i) ((d i).rawGenerator t*W i t) t) ∧
      (∀ t>0,IsPaperSymplectic (W i t)) ∧
      Tendsto (fun t=>((d i).rawFrame t)⁻¹*W i t) atTop (𝓝 (1:Mat4))) :
    ∃ a>ell, ∃ K ≥ 0, ∃ F : ι → ℝ → Mat4, ∀ i t, a<t →
      W i t=restoredFundamental (d i).rawFrame (F i) t ∧
      ‖(F i t)⁻¹-1‖ ≤ uvLinearConstant c*((d i).epsOsc t+(d i).epsRem t) ∧
      ‖(F i t)⁻¹-1‖ ≤ 1 ∧ ‖F i t‖ ≤ 2 ∧
      ‖symplecticVacuumCovariance (W i t)-(1/2:ℝ) • (1:Mat4)‖ ≤ K/t ∧
      0 ≤ retainedBDNu (W i) t-1/2 ∧ retainedBDNu (W i) t-1/2 ≤ K^2/t^2 := by
  obtain ⟨a,ha,F,W0,h0⟩ := uv_uniform_L1_global d hc hUV (fun t=>A/t)
    (inverse_envelope_tendsto A) hdom hRaw hG
  have heq i := uv_L1_normalized_global_unique (d i) (h0 i).1 (hSol i).1
    (h0 i).2.1 (hSol i).2.1 (hG i) (h0 i).2.2.2.1 (hSol i).2.2.2
  let K := (3/2:ℝ)*uvLinearConstant c*A
  have hC : 0 ≤ uvLinearConstant c := (by norm_num : (0:ℝ) ≤ 1).trans (uvLinearConstant_ge_one hc)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨a,ha,K,hK,F,?_⟩
  intro i t ht
  have ht0 : 0<t := (hUV i).xMin_pos.trans (ha.trans ht)
  have htail := (h0 i).2.2.2.2.1 t ht
  rw [heq i t ht0] at htail
  obtain ⟨hF,_,hFs,hIs,hFn,_,_,hIc⟩ := (h0 i).2.2.2.2.2.2 t ht
  have hcov : ‖symplecticVacuumCovariance (W i t)-(1/2:ℝ) • (1:Mat4)‖ ≤ K/t := by
    rw [htail]
    have hh := orthogonal_covariance_error (uv_rawFrame_orthogonal (d i) t) (F i t)
    have hq : ‖F i t-1‖+‖F i t-1‖^2/2 ≤ (3/2:ℝ)*‖F i t-1‖ := by
      nlinarith [norm_nonneg (F i t-1)]
    calc
      _ ≤ ‖F i t-1‖+‖F i t-1‖^2/2 := hh
      _ ≤ (3/2:ℝ)*‖F i t-1‖ := hq
      _ ≤ (3/2:ℝ)*(uvLinearConstant c*(A/t)) := mul_le_mul_of_nonneg_left hF (by norm_num)
      _ = K/t := by dsimp [K]; ring
  exact ⟨htail,hIc,hIs,hFn,hcov,
    retained_nu_from_pure_covariance_tail ((hSol i).2.2.1 t ht0) hK ht0 hcov⟩

/-- The period may be unbounded over the parameter family; the comparison
uses only periodShift r t ≥ t and needs no uniform positive lower bound on |r|. -/
theorem uniform_retained_nu_period_bound {ι : Type*} (W : ι → ℝ → Mat4) (r : ι → ℝ)
    {K b : ℝ} (hK : 0 ≤ K) (hb : 0<b) (hr : ∀ i,r i ≠ 0)
    (hnu : ∀ i t,b ≤ t → 0 ≤ retainedBDNu (W i) t-1/2 ∧
      retainedBDNu (W i) t-1/2 ≤ K^2/t^2) :
    ∀ i t,b ≤ t → retainedEnvironmentPeriodError (W i) (r i) t ≤ 2*K^2/t^2 := by
  intro i t ht
  have ht0 := hb.trans_le ht
  have hst := periodShift_ge (hr i) ht0.le
  have h1 := hnu i t ht
  have h2 := hnu i (periodShift (r i) t) (ht.trans hst)
  have hsq := pow_le_pow_left₀ ht0.le hst 2
  have hd := div_le_div_of_nonneg_left (sq_nonneg K) (sq_pos_of_pos ht0) hsq
  unfold retainedEnvironmentPeriodError
  apply abs_le.mpr
  have hnn : 0 ≤ K^2/t^2 := div_nonneg (sq_nonneg K) (sq_nonneg t)
  have he : 2*K^2/t^2=2*(K^2/t^2) := by ring
  rw [he]
  constructor <;> linarith [h1.1,h1.2,h2.1,h2.2]


/-- Finite-interval response bounds of the same normalized raw family. The
common W bound is obtained from the raw coefficient mass, not supplied. -/
theorem uniform_retained_response_family {ι : Type*} (d : ι → UVKernelData)
    {ell c A : ℝ} (hc : 0 ≤ c) (hA : 0 ≤ A) (hUV : ∀ i,UVHypotheses (d i) ell c)
    (hdom : ∀ i t,ell ≤ t → (d i).epsUV t ≤ A/t)
    (hRaw : ∀ i,LocallyIntegrableOn (d i).rawGenerator (Ioi (0:ℝ)) volume)
    (hG : ∀ i,∀ᵐ t,0<t → ((d i).rawGenerator t).transpose*omega4+omega4*(d i).rawGenerator t=0)
    (hFinite : ∀ l>0,∀ b ≥ l,∃ J ≥ 0,∀ i,(∫ t in Icc l b,‖(d i).rawGenerator t‖) ≤ J)
    (W : ι → ℝ → Mat4)
    (hSol : ∀ i,LocallyACMatrixOnIoi (W i) 0 ∧
      (∀ᵐ t,0<t → HasDerivAt (W i) ((d i).rawGenerator t*W i t) t) ∧
      (∀ t>0,IsPaperSymplectic (W i t)) ∧
      Tendsto (fun t=>((d i).rawFrame t)⁻¹*W i t) atTop (𝓝 (1:Mat4))) :
    ∀ l u : ℝ,0<l → l ≤ u → ∃ K C M b : ℝ,0 ≤ K ∧ 0 ≤ C ∧ 0 ≤ M ∧ 0<b ∧
      (∀ i t,b ≤ t → 0 ≤ retainedBDNu (W i) t-1/2 ∧ retainedBDNu (W i) t-1/2 ≤ K^2/t^2) ∧
      (∀ i x,x∈Icc l u → ∀ t ≥ b,|flowResponse (W i) x t| ≤ M ∧
        |flowResponse (W i) x (periodShift (d i).rInf t)-flowResponse (W i) x t| ≤ C*A/t) := by
  have hcore i t (ht : ell ≤ t) : (d i).epsOsc t+(d i).epsRem t ≤ A/t :=
    (le_add_of_nonneg_right ((hUV i).epsTurn_nonneg t ht)).trans (hdom i t ht)
  obtain ⟨a,ha,K,hK,F,hF⟩ := uniform_normalized_family_tail d hc hA hUV hcore hRaw hG W hSol
  intro l u hl hlu
  let b := max (a+1) (u+1)
  have hba : a<b := by dsimp [b]; linarith [le_max_left (a+1) (u+1)]
  have hub : u<b := by dsimp [b]; linarith [le_max_right (a+1) (u+1)]
  have hlb : l ≤ b := hlu.trans hub.le
  have hb0 : 0<b := hl.trans_le hlb
  obtain ⟨J,hJ,hMass⟩ := hFinite l hl b hlb
  have hWb i : ‖W i b‖ ≤ 2 := by
    obtain ⟨ht,_,_,hn,_⟩ := hF i b hba
    rw [ht]
    have hh := norm_mul_le ((d i).rawFrame b) (F i b)
    rw [orthogonal4_opNorm (uv_rawFrame_orthogonal (d i) b),one_mul] at hh
    exact hh.trans hn
  have hw := ac_hamiltonian_family_norm_bound (fun i=>(d i).rawGenerator) W hl hlb hRaw hMass
    (fun i=>(hSol i).1) (fun i=>(hSol i).2.1) hG
    (fun i=>(hSol i).2.2.1 b hb0) hWb
  let Z := 2*Real.exp J
  let C := 8*uvLinearConstant c*Z^2
  let M := 4*Z^2
  have hC0 := uvLinearConstant_ge_one hc
  have hCn : 0 ≤ uvLinearConstant c := (by norm_num : (0:ℝ) ≤ 1).trans hC0
  refine ⟨K,C,M,b,hK,by dsimp [C,Z]; positivity,by dsimp [M]; positivity,hb0,?_,?_⟩
  · intro i t ht
    exact (hF i t (hba.trans_le ht)).2.2.2.2.2
  · intro i x hx t ht
    have hta := hba.trans_le ht
    have ht0 := hb0.trans_le ht
    have hx0 := hl.trans_le hx.1
    have hsq : ‖W i x‖^2 ≤ Z^2 := pow_le_pow_left₀ (norm_nonneg _)
      (hw i x ⟨hx.1,hx.2.trans hub.le⟩) 2
    obtain ⟨htail,_,hsmall,_,_⟩ := hF i t hta
    constructor
    · have hQ := preparationReducedFlow_norm (d i) (W i) (F i) x t hsmall
      have hdet := abs_det_le_opNorm_sq (systemBlock (preparationReducedFlow (d i) (W i) (F i) x t))
      have hn := (systemBlock_opNorm_le (preparationReducedFlow (d i) (W i) (F i) x t)).trans hQ
      have hsq0 := pow_le_pow_left₀ (norm_nonneg _) hn 2
      change |Matrix.det (systemBlock (fundamentalFlow (W i) x t))| ≤ M
      rw [← preparationReducedFlow_systemDet (d i) (W i) (F i) x t htail]
      dsimp [M]
      nlinarith only [hdet,hsq0,hsq]
    · have hp := (raw_channel_periodic_at (d i) (hUV i) hC0
        (fun v hv=>(hF i v (hta.trans_le hv)).2.1)
        (fun v hv=>(hF i v (hta.trans_le hv)).2.2.1)
        (fun v hv=>(hF i v (hta.trans_le hv)).1)
        (hSol i).2.2.1 (0:Mat2)
        (by rw [Matrix.posSemidef_iff_dotProduct_mulVec]; constructor <;> simp)
        x hx0 (ha.le.trans hta.le)).1
      have hz : ∀ v,Matrix.det (flowNoise (W i) (0:Mat2) x v)=0 := by
        intro v
        simp [flowNoise,msChannelNoise,Matrix.det_zero]
      simp only [hz,sub_self,abs_zero,add_zero,Matrix.det_zero,mul_zero,zero_mul,add_zero,mul_one] at hp
      have hcoeff : 8*uvLinearConstant c*‖W i x‖^2 ≤ C :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
      have heps : 0 ≤ (d i).epsUV t := add_nonneg
        (add_nonneg ((hUV i).epsOsc_nonneg t (ha.le.trans hta.le))
          ((hUV i).epsRem_nonneg t (ha.le.trans hta.le)))
        ((hUV i).epsTurn_nonneg t (ha.le.trans hta.le))
      exact hp.trans ((mul_le_mul hcoeff (hdom i t (ha.le.trans hta.le)) heps
        (by dsimp [C,Z]; positivity)).trans_eq (by ring))


lemma retained_noise_determinant_eq_square (W : ℝ → Mat4) (x t : ℝ) :
    Matrix.det (retainedFlowNoise W x t)=retainedFlowY W x t^2 := by
  have hn : 0 ≤ Matrix.det (retainedFlowNoise W x t) := by
    unfold retainedFlowNoise flowNoise
    rw [msChannelNoise_det]
    exact mul_nonneg (sq_nonneg _) (retainedBDEnvironment_posSemidef W t).det_nonneg
  exact (Real.sq_sqrt hn).symm

lemma retained_noise_nonneg (W : ℝ → Mat4) (x t : ℝ) : 0 ≤ retainedFlowY W x t :=
  Real.sqrt_nonneg _

lemma retained_noise_size {W : ℝ → Mat4} {x t Q M : ℝ}
    (hx : IsPaperSymplectic (W x)) (ht : IsPaperSymplectic (W t))
    (hQ : retainedBDNu W t ≤ Q) (hM : |flowResponse W x t| ≤ M) :
    retainedFlowY W x t ≤ Q*(1+M) := by
  have hy : retainedFlowY W x t=retainedBDNu W t*|1-flowResponse W x t| :=
    msChannelNoise_y_identity (paperSymplectic_topLeft (paperSymplectic_mul hx (paperSymplectic_inverse ht)))
  have hresp : |1-flowResponse W x t| ≤ 1+M := by
    have hh := abs_sub 1 (flowResponse W x t)
    norm_num only [abs_one] at hh
    linarith
  rw [hy]
  exact mul_le_mul hQ hresp (abs_nonneg _) ((Real.sqrt_nonneg _).trans hQ)

lemma scalar_square_difference_bound {a b Z : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : a ≤ Z) (hB : b ≤ Z) :
    |b^2-a^2| ≤ 2*Z*|b-a| := by
  have he : b^2-a^2=(b+a)*(b-a) := by ring
  rw [he,abs_mul,abs_of_nonneg (add_nonneg hb ha)]
  exact mul_le_mul_of_nonneg_right (by linarith : b+a ≤ 2*Z) (abs_nonneg _)

/-- Explicit first-order response and second-order environment errors for
the physical preparation-dependent noise, including determinant zero. -/
theorem uniform_retained_noise_from_response {ι : Type*}
    (W : ι → ℝ → Mat4) (r : ι → ℝ) {l u K C M A b : ℝ}
    (hl : 0<l) (hb : 0<b) (hK : 0 ≤ K) (hC : 0 ≤ C) (hM : 0 ≤ M) (hA : 0 ≤ A)
    (hr : ∀ i,r i ≠ 0) (hS : ∀ i t,0<t → IsPaperSymplectic (W i t))
    (hnu : ∀ i t,b ≤ t → 0 ≤ retainedBDNu (W i) t-1/2 ∧ retainedBDNu (W i) t-1/2 ≤ K^2/t^2)
    (hresp : ∀ i x,x∈Icc l u → ∀ t ≥ b,|flowResponse (W i) x t| ≤ M ∧
      |flowResponse (W i) x (periodShift (r i) t)-flowResponse (W i) x t| ≤ C*A/t) :
    let Q := 1/2+K^2/b^2
    ∀ i x,x∈Icc l u → ∀ t ≥ b,
      retainedEnvironmentPeriodError (W i) (r i) t ≤ 2*K^2/t^2 ∧
      |retainedFlowY (W i) x (periodShift (r i) t)-retainedFlowY (W i) x t| ≤
        Q*C*A/t+2*(1+M)*K^2/t^2 ∧
      |Matrix.det (retainedFlowNoise (W i) x (periodShift (r i) t))-
        Matrix.det (retainedFlowNoise (W i) x t)| ≤
        2*Q^2*(1+M)*C*A/t+4*Q*(1+M)^2*K^2/t^2 := by
  let Q := 1/2+K^2/b^2
  have hQ0 : 0 ≤ Q := by dsimp [Q]; positivity
  have hM1 : 0 ≤ 1+M := by linarith
  have hnub : ∀ i t,b ≤ t → retainedBDNu (W i) t ≤ Q := by
    intro i t ht
    have hsq := pow_le_pow_left₀ hb.le ht 2
    have hdiv := div_le_div_of_nonneg_left (sq_nonneg K) (sq_pos_of_pos hb) hsq
    dsimp [Q]
    linarith [(hnu i t ht).2]
  have hper := uniform_retained_nu_period_bound W r hK hb hr hnu
  dsimp only
  intro i x hx t ht
  have ht0 := hb.trans_le ht
  have hx0 := hl.trans_le hx.1
  have hst := periodShift_ge (hr i) ht0.le
  have hs0 := ht0.trans_le hst
  have hbt := ht.trans hst
  have hy := retainedFlowY_period_bound (hS i x hx0) (hS i t ht0) (hS i _ hs0)
    (hnub i _ hbt) (hresp i x hx t ht).1
  have hyb : |retainedFlowY (W i) x (periodShift (r i) t)-retainedFlowY (W i) x t| ≤
      Q*C*A/t+2*(1+M)*K^2/t^2 := by
    exact hy.trans ((add_le_add (mul_le_mul_of_nonneg_left (hresp i x hx t ht).2 hQ0)
      (mul_le_mul_of_nonneg_left (hper i t ht) hM1)).trans_eq (by ring))
  refine ⟨hper i t ht,hyb,?_⟩
  rw [retained_noise_determinant_eq_square,retained_noise_determinant_eq_square]
  have hsquare := scalar_square_difference_bound (retained_noise_nonneg (W i) x t)
    (retained_noise_nonneg (W i) x (periodShift (r i) t))
    (retained_noise_size (hS i x hx0) (hS i t ht0) (hnub i t ht) (hresp i x hx t ht).1)
    (retained_noise_size (hS i x hx0) (hS i _ hs0) (hnub i _ hbt) (hresp i x hx _ hbt).1)
  exact hsquare.trans ((mul_le_mul_of_nonneg_left hyb
    (by positivity : 0 ≤ 2*(Q*(1+M)))).trans_eq (by ring))

/-- Completed generic retained-environment uniformity, with no assumed
solution bound or assumed one-period difference. The environment is the
actual marginal of the same pure raw covariance at each preparation time. -/
theorem uniform_retained_environment_complete {ι : Type*} (d : ι → UVKernelData)
    {ell c A : ℝ} (hc : 0 ≤ c) (hA : 0 ≤ A) (hUV : ∀ i,UVHypotheses (d i) ell c)
    (hdom : ∀ i t,ell ≤ t → (d i).epsUV t ≤ A/t)
    (hRaw : ∀ i,LocallyIntegrableOn (d i).rawGenerator (Ioi (0:ℝ)) volume)
    (hG : ∀ i,∀ᵐ t,0<t → ((d i).rawGenerator t).transpose*omega4+omega4*(d i).rawGenerator t=0)
    (hFinite : ∀ l>0,∀ b ≥ l,∃ J ≥ 0,∀ i,(∫ t in Icc l b,‖(d i).rawGenerator t‖) ≤ J)
    (W : ι → ℝ → Mat4)
    (hSol : ∀ i,LocallyACMatrixOnIoi (W i) 0 ∧
      (∀ᵐ t,0<t → HasDerivAt (W i) ((d i).rawGenerator t*W i t) t) ∧
      (∀ t>0,IsPaperSymplectic (W i t)) ∧
      Tendsto (fun t=>((d i).rawFrame t)⁻¹*W i t) atTop (𝓝 (1:Mat4))) :
    ∀ l u : ℝ,0<l → l ≤ u → ∃ K C M b : ℝ,0 ≤ K ∧ 0 ≤ C ∧ 0 ≤ M ∧ 0<b ∧
      let Q := 1/2+K^2/b^2
      (∀ i t,b ≤ t → 0 ≤ retainedBDNu (W i) t-1/2 ∧ retainedBDNu (W i) t-1/2 ≤ K^2/t^2) ∧
      (∀ i x,x∈Icc l u → ∀ t ≥ b,
        |flowResponse (W i) x (periodShift (d i).rInf t)-flowResponse (W i) x t| ≤ C*A/t ∧
        retainedEnvironmentPeriodError (W i) (d i).rInf t ≤ 2*K^2/t^2 ∧
        |retainedFlowY (W i) x (periodShift (d i).rInf t)-retainedFlowY (W i) x t| ≤
          Q*C*A/t+2*(1+M)*K^2/t^2 ∧
        |Matrix.det (retainedFlowNoise (W i) x (periodShift (d i).rInf t))-
          Matrix.det (retainedFlowNoise (W i) x t)| ≤
          2*Q^2*(1+M)*C*A/t+4*Q*(1+M)^2*K^2/t^2) := by
  intro l u hl hlu
  obtain ⟨K,C,M,b,hK,hC,hM,hb,hnu,hresp⟩ :=
    uniform_retained_response_family d hc hA hUV hdom hRaw hG hFinite W hSol l u hl hlu
  have hnoise := uniform_retained_noise_from_response W (fun i=>(d i).rInf) hl hb hK hC hM hA
    (fun i=>(hUV i).rInf_ne_zero) (fun i=>(hSol i).2.2.1) hnu hresp
  exact ⟨K,C,M,b,hK,hC,hM,hb,hnu,fun i x hx t ht=>⟨(hresp i x hx t ht).2,hnoise i x hx t ht⟩⟩

end Mukanov

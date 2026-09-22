import Mukanov.Persistent.L1UVCompletion

/-! Uniform canonical normalization from common tail envelopes. Uniformity is
derived before choosing the parameter: no inference from pointwise convergence
and compactness is used. -/
namespace Mukanov
open MeasureTheory Set Filter Topology
open scoped Matrix.Norms.L2Operator

lemma uvLinearConstant_ge_one {cK : ℝ} (hc : 0 ≤ cK) :
    1 ≤ uvLinearConstant cK := by
  unfold uvLinearConstant
  exact le_add_of_nonneg_right (by positivity)


/-- One cutoff is chosen from one envelope before any member of the family.
The third bound also gives the uniform inverse/norm controls used downstream. -/
theorem uv_uniform_cutoff {ι : Type*} (d : ι → UVKernelData)
    {xMin cK : ℝ} (hc : 0 ≤ cK) (h : ∀ i, UVHypotheses (d i) xMin cK)
    (η : ℝ → ℝ) (hη : Tendsto η atTop (𝓝 (0 : ℝ)))
    (hdom : ∀ i t, xMin ≤ t → (d i).epsOsc t + (d i).epsRem t ≤ η t) :
    ∃ a > xMin, ∀ i t, a ≤ t →
      ‖(d i).P t‖ ≤ (1/2 : ℝ) ∧
      (2*cK+3)*((d i).epsOsc t+(d i).epsRem t) ≤ 1 ∧
      uvLinearConstant cK*((d i).epsOsc t+(d i).epsRem t) ≤ 1 := by
  have hC := uvLinearConstant_ge_one hc
  have h1 := hη.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))
  have h2 : ∀ᶠ t in atTop, (2*cK+3)*η t<1 := by
    have ht : Tendsto (fun t => (2*cK+3)*η t) atTop (𝓝 (0:ℝ)) := by
      simpa only [mul_zero] using hη.const_mul (2*cK+3)
    exact ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))
  have h3 : ∀ᶠ t in atTop, uvLinearConstant cK*η t<1 := by
    have ht : Tendsto (fun t => uvLinearConstant cK*η t) atTop (𝓝 (0:ℝ)) := by
      simpa only [mul_zero] using hη.const_mul (uvLinearConstant cK)
    exact ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))
  obtain ⟨b,hb⟩ := eventually_atTop.mp (h1.and (h2.and h3))
  refine ⟨max b (xMin+1),by linarith [le_max_right b (xMin+1)],?_⟩
  intro i t ht
  have htm : xMin ≤ t := by linarith [le_max_right b (xMin+1)]
  have hb0 := hb t ((le_max_left b (xMin+1)).trans ht)
  have hdom0 := hdom i t htm
  refine ⟨?_,?_,?_⟩
  · have hp := (h i).oscillatoryPrimitiveBound t htm
    have he := (h i).epsRem_nonneg t htm
    linarith
  · exact (mul_le_mul_of_nonneg_left hdom0 (by positivity : 0 ≤ 2*cK+3)).trans hb0.2.1.le
  · exact (mul_le_mul_of_nonneg_left hdom0 (by linarith : 0 ≤ uvLinearConstant cK)).trans hb0.2.2.le

/-- Actual Volterra solutions at the original local-L1/AC regularity, with
one common cutoff and one explicit constant for the whole family. -/
theorem uv_uniform_L1_canonical {ι : Type*} (d : ι → UVKernelData)
    {xMin cK : ℝ} (hc : 0 ≤ cK) (h : ∀ i, UVHypotheses (d i) xMin cK)
    (η : ℝ → ℝ) (hη : Tendsto η atTop (𝓝 (0 : ℝ)))
    (hdom : ∀ i t, xMin ≤ t → (d i).epsOsc t + (d i).epsRem t ≤ η t)
    (hG : ∀ i, ∀ᵐ t, 0<t → ((d i).rawGenerator t).transpose*omega4+
      omega4*(d i).rawGenerator t=0) :
    ∃ a > xMin, ∃ F : ι → ℝ → Mat4, ∀ i,
      LocallyACMatrixOnIoi (F i) a ∧
      (∀ᵐ t, a<t → HasDerivAt (F i) (((d i).KoscRot t+(d i).KremRot t)*F i t) t) ∧
      (∀ t>a, IsPaperSymplectic (F i t)) ∧ Tendsto (F i) atTop (𝓝 (1:Mat4)) ∧
      LocallyACMatrixOnIoi (restoredFundamental (d i).rawFrame (F i)) a ∧
      (∀ᵐ t, a<t → HasDerivAt (restoredFundamental (d i).rawFrame (F i))
        ((d i).rawGenerator t*restoredFundamental (d i).rawFrame (F i) t) t) ∧
      (∀ t>a, IsPaperSymplectic (restoredFundamental (d i).rawFrame (F i) t)) ∧
      (∀ t>a, ‖F i t-1‖ ≤ uvLinearConstant cK*η t ∧
        ‖(F i t)⁻¹-1‖ ≤ uvLinearConstant cK*η t ∧
        ‖F i t-1‖ ≤ 1 ∧ ‖(F i t)⁻¹-1‖ ≤ 1 ∧ ‖F i t‖ ≤ 2 ∧ ‖(F i t)⁻¹‖ ≤ 2 ∧
        ‖F i t-1‖ ≤ uvLinearConstant cK*((d i).epsOsc t+(d i).epsRem t) ∧
        ‖(F i t)⁻¹-1‖ ≤ uvLinearConstant cK*((d i).epsOsc t+(d i).epsRem t)) := by
  obtain ⟨a,ha,hcut⟩ := uv_uniform_cutoff d hc h η hη hdom
  have hsmall i : ∀ t∈Ici a, ‖(d i).P t‖ ≤ (1/2:ℝ) := fun t ht => (hcut i t ht).1
  have hm i := uv_tail_measurability (h i) ha (hsmall i)
  let hL i := uv_transformed_generator_integrable (h i) ha.le (hsmall i) (hm i).1 (hm i).2
  let F i := dressedFundamental a (d i).P (d i).KoscRot (d i).KremRot (hL i)
  refine ⟨a,ha,F,?_⟩
  intro i
  have hk := (uv_rotated_hamiltonian_ae (h i) (hG i)).mono (fun t ht hta => ht (ha.trans hta))
  have hf := uv_L1_canonical_tail (h i) ha.le (hsmall i) (hm i).1 (hm i).2 hk
  have hr := uv_L1_raw_tail (h i) ha.le (hsmall i) (hm i).1 (hm i).2 hk
  refine ⟨hf.1,hf.2.1,hf.2.2.1,hf.2.2.2.1,hr.1,hr.2.1,hr.2.2,?_⟩
  intro t ht
  have hlin : ‖F i t-1‖ ≤ uvLinearConstant cK*((d i).epsOsc t+(d i).epsRem t) :=
    uv_canonical_linear_bound (h i) ha.le ht.le (hsmall i) (hm i).1 (hm i).2 (hcut i t ht.le).2.1
  have hC : 0 ≤ uvLinearConstant cK := (by norm_num : (0:ℝ) ≤ 1).trans (uvLinearConstant_ge_one hc)
  have hb := hlin.trans (mul_le_mul_of_nonneg_left (hdom i t (ha.le.trans ht.le)) hC)
  have hlin1 := hlin.trans (hcut i t ht.le).2.2
  have hi : ‖(F i t)⁻¹-1‖ = ‖F i t-1‖ := paperSymplectic_inverse_error_norm (hf.2.2.1 t ht)
  have hnorm : ∀ A : Mat4, ‖A-1‖ ≤ 1 → ‖A‖ ≤ 2 := by
    intro A hA
    have hh := norm_add_le (A-1) (1:Mat4)
    simp only [sub_add_cancel,norm_one] at hh
    linarith
  exact ⟨hb,hi.trans_le hb,hlin1,hi.trans_le hlin1,hnorm _ hlin1,hnorm _ (hi.trans_le hlin1),hlin,hi.trans_le hlin⟩

/-- Uniform convergence is an epsilon/common-cutoff statement, not a
pointwise limit later promoted to a uniform one by compactness. -/
theorem uv_uniform_normalization_limit {ι : Type*} {F : ι → ℝ → Mat4}
    {η : ℝ → ℝ} {a C : ℝ} (hη : Tendsto η atTop (𝓝 (0:ℝ)))
    (hb : ∀ i t, a<t → ‖F i t-1‖ ≤ C*η t ∧ ‖(F i t)⁻¹-1‖ ≤ C*η t) :
    ∀ ε>0, ∃ b>a, ∀ i t, b≤t → ‖F i t-1‖<ε ∧ ‖(F i t)⁻¹-1‖<ε := by
  intro ε hε
  have hlim : Tendsto (fun t => C*η t) atTop (𝓝 (0:ℝ)) := by
    simpa only [mul_zero] using hη.const_mul C
  obtain ⟨b,hb0⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hε))
  refine ⟨max b (a+1),by linarith [le_max_right b (a+1)],?_⟩
  intro i t ht
  have hta : a<t := by linarith [le_max_right b (a+1)]
  have he := hb0 t ((le_max_left b (a+1)).trans ht)
  exact ⟨(hb i t hta).1.trans_lt he,(hb i t hta).2.trans_lt he⟩


/-- A finite-interval coefficient norm gives an actual propagation norm.
The cutoff coefficient is integrable despite discontinuous endpoints; its
Volterra solution is identified with the given AC solution by uniqueness. -/
theorem ac_hamiltonian_interval_norm_bound {K W : ℝ → Mat4} {l b x M : ℝ}
    (hx : x ∈ Icc l b) (hKi : IntegrableOn K (Icc l b))
    (hMass : (∫ t in Icc l b, ‖K t‖) ≤ M)
    (hWAC : AbsolutelyContinuousOnInterval W b x)
    (hWd : ∀ᵐ t, t ∈ Icc l b → HasDerivAt W (K t*W t) t)
    (hHam : ∀ᵐ t, t ∈ Icc l b → (K t).transpose*omega4+omega4*K t=0)
    (hWb : IsPaperSymplectic (W b)) : ‖W x‖ ≤ Real.exp M*‖W b‖ := by
  classical
  let L : ℝ → Mat4 := (Icc l b).indicator K
  have hLi : Integrable L := (integrable_indicator_iff measurableSet_Icc).mpr hKi
  have hLHam : ∀ᵐ t, (L t).transpose*omega4+omega4*L t=0 := by
    filter_upwards [hHam] with t ht
    by_cases hm : t ∈ Icc l b
    · simpa only [L,indicator_of_mem hm] using ht hm
    · simp [L,hm]
  let Z := volterraSeries L hLi
  have hZsym t : IsPaperSymplectic (Z t) := volterraSeries_hamiltonian_symplectic L hLi hLHam t
  have htail0 : volterraTail L b=0 := by
    unfold volterraTail
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hm : t ∉ Icc l b := by intro htb; exact (not_le.mpr ht) htb.2
    simp [L,hm]
  have hZb : Z b=1 := by
    have hh := volterraSeries_sharp_tail L hLi b
    rw [htail0,Real.exp_zero,sub_self] at hh
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hh (norm_nonneg _)))
  have hmass : volterraMass L ≤ M := by
    have he : (fun t => ‖L t‖)=(Icc l b).indicator (fun t => ‖K t‖) := by
      funext t
      by_cases hm : t ∈ Icc l b <;> simp [L,hm]
    unfold volterraMass
    rw [he,integral_indicator measurableSet_Icc]
    exact hMass
  have hZnorm : ‖Z x‖ ≤ Real.exp M := by
    have ht := (volterraTail_le_mass hLi x).trans hmass
    have hex := Real.exp_le_exp.mpr ht
    have hsharp := volterraSeries_sharp_tail L hLi x
    have hh := norm_add_le (Z x-1) (1:Mat4)
    simp only [sub_add_cancel,norm_one] at hh
    change ‖Z x-1‖ ≤ _ at hsharp
    linarith
  let V : ℝ → Mat4 := fun t => Z t*W b
  have hV : AbsolutelyContinuousOnInterval V b x :=
    ac_matrix_mul ((volterraSeries_ac_and_ae L hLi).1 b x) (ac_constant (W b) b x)
  have hseg : uIcc b x ⊆ Icc l b := by
    rw [uIcc_of_ge hx.2]
    intro t ht
    exact ⟨hx.1.trans ht.1,ht.2⟩
  have hVd : ∀ᵐ t, t ∈ uIcc b x → HasDerivAt V (K t*V t) t := by
    filter_upwards [(volterraSeries_ac_and_ae L hLi).2] with t ht
    intro hm
    have hd := ht.mul_const (W b)
    simpa only [V,Z,L,indicator_of_mem (hseg hm),mul_assoc] using hd
  have hVb : V b=W b := by dsimp only [V]; rw [hZb,one_mul]
  have he := ac_hamiltonian_initial_unique hV hWAC hVd
    (hWd.mono (fun t ht hm => ht (hseg hm)))
    (hHam.mono (fun t ht hm => ht (hseg hm)))
    (paperSymplectic_mul (hZsym x) hWb) hVb
  rw [← he]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hZnorm (norm_nonneg _))


/-- The normalized tails are continued without changing their final-time
values. Every family member solves the same raw equation used in the paper. -/
theorem uv_uniform_L1_global {ι : Type*} (d : ι → UVKernelData)
    {xMin cK : ℝ} (hc : 0 ≤ cK) (h : ∀ i, UVHypotheses (d i) xMin cK)
    (η : ℝ → ℝ) (hη : Tendsto η atTop (𝓝 (0 : ℝ)))
    (hdom : ∀ i t, xMin ≤ t → (d i).epsOsc t+(d i).epsRem t ≤ η t)
    (hRaw : ∀ i, LocallyIntegrableOn (d i).rawGenerator (Ioi (0:ℝ)) volume)
    (hG : ∀ i, ∀ᵐ t, 0<t → ((d i).rawGenerator t).transpose*omega4+
      omega4*(d i).rawGenerator t=0) :
    ∃ a > xMin, ∃ F W : ι → ℝ → Mat4, ∀ i,
      LocallyACMatrixOnIoi (W i) 0 ∧
      (∀ᵐ t, 0<t → HasDerivAt (W i) ((d i).rawGenerator t*W i t) t) ∧
      (∀ t>0, IsPaperSymplectic (W i t)) ∧
      Tendsto (fun t => ((d i).rawFrame t)⁻¹*W i t) atTop (𝓝 (1:Mat4)) ∧
      (∀ t>a, W i t=restoredFundamental (d i).rawFrame (F i) t) ∧
      (∀ t>a, IsPaperSymplectic (F i t)) ∧
      (∀ t>a, ‖F i t-1‖ ≤ uvLinearConstant cK*η t ∧
        ‖(F i t)⁻¹-1‖ ≤ uvLinearConstant cK*η t ∧
        ‖F i t-1‖ ≤ 1 ∧ ‖(F i t)⁻¹-1‖ ≤ 1 ∧ ‖F i t‖ ≤ 2 ∧ ‖(F i t)⁻¹‖ ≤ 2 ∧
        ‖F i t-1‖ ≤ uvLinearConstant cK*((d i).epsOsc t+(d i).epsRem t) ∧
        ‖(F i t)⁻¹-1‖ ≤ uvLinearConstant cK*((d i).epsOsc t+(d i).epsRem t)) := by
  classical
  obtain ⟨a,ha,F,hF⟩ := uv_uniform_L1_canonical d hc h η hη hdom hG
  have hexi (i : ι) : ∃ W : ℝ → Mat4,
      LocallyACMatrixOnIoi W 0 ∧
      (∀ᵐ t, 0<t → HasDerivAt W ((d i).rawGenerator t*W t) t) ∧
      (∀ t>0, IsPaperSymplectic (W t)) ∧
      (∀ t>a, W t=restoredFundamental (d i).rawFrame (F i) t) := by
    obtain ⟨_,_,_,_,hrAC,hrd,hrs,_⟩ := hF i
    have hlocal : ∀ b>0, ∀ c>0, IntervalIntegrable (d i).rawGenerator volume b c := by
      intro b hb c hc0
      apply (intervalIntegrable_iff' (by finiteness)).mpr
      exact (hRaw i).integrableOn_compact_subset
        (fun t ht => positive_of_mem_uIcc hb hc0 ht) isCompact_uIcc
    exact hamiltonian_L1_global_fundamental ((h i).xMin_pos.trans ha) hlocal (hG i) hrAC hrd hrs
  choose W hWAC hWd hWs hWt using hexi
  refine ⟨a,ha,F,W,?_⟩
  intro i
  obtain ⟨_,_,hsF,htF,_,_,_,hbF⟩ := hF i
  refine ⟨hWAC i,hWd i,hWs i,?_,hWt i,hsF,hbF⟩
  apply htF.congr'
  filter_upwards [eventually_gt_atTop a] with t ht
  rw [hWt i t ht]
  change F i t=((d i).rawFrame t)⁻¹*((d i).rawFrame t*F i t)
  rw [← mul_assoc,paperSymplectic_inv_mul (uv_rawFrame_symplectic (d i) t),one_mul]

/-- Uniform propagation on a compact final-time interval follows from a
uniform L1 bound for the raw coefficients, not from an assumed bound on W. -/
theorem ac_hamiltonian_family_norm_bound {ι : Type*} (K W : ι → ℝ → Mat4)
    {l b M : ℝ} (hl : 0<l) (hlb : l≤b)
    (hK : ∀ i, LocallyIntegrableOn (K i) (Ioi (0:ℝ)) volume)
    (hMass : ∀ i, (∫ t in Icc l b, ‖K i t‖) ≤ M)
    (hWAC : ∀ i, LocallyACMatrixOnIoi (W i) 0)
    (hWd : ∀ i, ∀ᵐ t, 0<t → HasDerivAt (W i) (K i t*W i t) t)
    (hHam : ∀ i, ∀ᵐ t, 0<t → (K i t).transpose*omega4+omega4*K i t=0)
    (hWs : ∀ i, IsPaperSymplectic (W i b)) (hWb : ∀ i, ‖W i b‖ ≤ 2) :
    ∀ i x, x ∈ Icc l b → ‖W i x‖ ≤ 2*Real.exp M := by
  intro i x hx
  have hKi := (hK i).integrableOn_compact_subset
    (fun t (ht : t ∈ Icc l b) => hl.trans_le ht.1) isCompact_Icc
  have hn := ac_hamiltonian_interval_norm_bound hx hKi (hMass i)
    (hWAC i b x (hl.trans_le hlb) (hl.trans_le hx.1))
    ((hWd i).mono (fun t ht hm => ht (hl.trans_le hm.1)))
    ((hHam i).mono (fun t ht hm => ht (hl.trans_le hm.1))) (hWs i)
  calc
    _ ≤ Real.exp M*‖W i b‖ := hn
    _ ≤ Real.exp M*2 := mul_le_mul_of_nonneg_left (hWb i) (Real.exp_pos M).le
    _ = _ := by ring


/-- Uniform state part of the source theorem. Both the parameter and the
positive compact final-time interval use one preparation cutoff and one
constant. Finite-time bounds are proved from raw L1 coefficient bounds. -/
theorem uv_uniform_L1_state {ι : Type*} (d : ι → UVKernelData)
    {xMin cK : ℝ} (hc : 0 ≤ cK) (h : ∀ i, UVHypotheses (d i) xMin cK)
    (η : ℝ → ℝ) (hη : Tendsto η atTop (𝓝 (0 : ℝ)))
    (hdom : ∀ i t, xMin ≤ t → (d i).epsOsc t+(d i).epsRem t ≤ η t)
    (hRaw : ∀ i, LocallyIntegrableOn (d i).rawGenerator (Ioi (0:ℝ)) volume)
    (hG : ∀ i, ∀ᵐ t, 0<t → ((d i).rawGenerator t).transpose*omega4+
      omega4*(d i).rawGenerator t=0)
    (hFinite : ∀ l>0, ∀ b≥l, ∃ M≥0, ∀ i,
      (∫ t in Icc l b, ‖(d i).rawGenerator t‖) ≤ M)
    (Sigma : ι → ℝ → Mat4) (eps : ℝ → ℝ)
    (hIn : ∀ i t, xMin≤t → ‖Sigma i t-(1/2:ℝ) • (1:Mat4)‖ ≤ eps t)
    (heps : Tendsto eps atTop (𝓝 (0:ℝ))) :
    ∃ W : ι → ℝ → Mat4,
      (∀ i, LocallyACMatrixOnIoi (W i) 0 ∧
        (∀ᵐ t, 0<t → HasDerivAt (W i) ((d i).rawGenerator t*W i t) t) ∧
        (∀ t>0, IsPaperSymplectic (W i t)) ∧
        Tendsto (fun t => ((d i).rawFrame t)⁻¹*W i t) atTop (𝓝 (1:Mat4))) ∧
      (∀ l r : ℝ, 0<l → l≤r → ∃ C b : ℝ, 0≤C ∧ 0<b ∧
        (∀ i x, x∈Icc l r → ∀ t≥b,
          ‖fundamentalFlow (W i) x t*Sigma i t*(fundamentalFlow (W i) x t).transpose-
            symplecticVacuumCovariance (W i x)‖ ≤ C*(η t+eps t)) ∧
        (∀ δ>0, ∃ T≥b, ∀ i x, x∈Icc l r → ∀ t≥T,
          ‖fundamentalFlow (W i) x t*Sigma i t*(fundamentalFlow (W i) x t).transpose-
            symplecticVacuumCovariance (W i x)‖<δ)) := by
  obtain ⟨a,ha,F,W,hW⟩ := uv_uniform_L1_global d hc h η hη hdom hRaw hG
  have hWAC i := (hW i).1
  have hWd i := (hW i).2.1
  have hWs i := (hW i).2.2.1
  have hWt i := (hW i).2.2.2.2.1
  have hFs i := (hW i).2.2.2.2.2.1
  have hFb i := (hW i).2.2.2.2.2.2
  have hC0 : 0≤uvLinearConstant cK := (by norm_num : (0:ℝ)≤1).trans (uvLinearConstant_ge_one hc)
  let J i t := ((d i).rawFrame t)⁻¹*W i t
  have hrestore i : restoredFundamental (d i).rawFrame (J i)=W i := by
    funext t
    change (d i).rawFrame t*(((d i).rawFrame t)⁻¹*W i t)=W i t
    rw [← mul_assoc,paperSymplectic_mul_inv (uv_rawFrame_symplectic (d i) t),one_mul]
  have hJt i t (ht : a<t) : J i t=F i t := by
    dsimp only [J]
    rw [hWt i t ht]
    change ((d i).rawFrame t)⁻¹*((d i).rawFrame t*F i t)=F i t
    rw [← mul_assoc,paperSymplectic_inv_mul (uv_rawFrame_symplectic (d i) t),one_mul]
  refine ⟨W,fun i => ⟨hWAC i,hWd i,hWs i,(hW i).2.2.2.1⟩,?_⟩
  intro l r hl hlr
  let b := max (a+1) (r+1)
  have hba : a<b := by dsimp [b]; linarith [le_max_left (a+1) (r+1)]
  have hrb : r<b := by dsimp [b]; linarith [le_max_right (a+1) (r+1)]
  have hlb : l≤b := hlr.trans hrb.le
  have hb0 : 0<b := hl.trans_le hlb
  obtain ⟨M,hM,hMass⟩ := hFinite l hl b hlb
  have hnormb i : ‖W i b‖ ≤ 2 := by
    rw [hWt i b hba]
    have hh := norm_mul_le ((d i).rawFrame b) (F i b)
    rw [orthogonal4_opNorm (uv_rawFrame_orthogonal (d i) b),one_mul] at hh
    exact hh.trans (hFb i b hba).2.2.2.2.1
  have hnorm := ac_hamiltonian_family_norm_bound (fun i => (d i).rawGenerator) W hl hlb
    hRaw hMass hWAC hWd hG (fun i => hWs i b hb0) hnormb
  let A := 2*Real.exp M
  let C := A^2*((3/2:ℝ)*uvLinearConstant cK+4)
  have hC : 0≤C := by dsimp [C,A]; positivity
  have hbound : ∀ i x, x∈Icc l r → ∀ t≥b,
      ‖fundamentalFlow (W i) x t*Sigma i t*(fundamentalFlow (W i) x t).transpose-
        symplecticVacuumCovariance (W i x)‖ ≤ C*(η t+eps t) := by
    intro i x hx t ht
    have hta := hba.trans_le ht
    have htm := ha.le.trans hta.le
    have hη0 : 0≤η t := (add_nonneg ((h i).epsOsc_nonneg t htm)
      ((h i).epsRem_nonneg t htm)).trans (hdom i t htm)
    have he0 : 0≤eps t := (norm_nonneg _).trans (hIn i t htm)
    have hnJ : ‖J i t-1‖ ≤ uvLinearConstant cK*η t := by rw [hJt i t hta]; exact (hFb i t hta).1
    have hJsmall : ‖J i t-1‖ ≤ 1 := by rw [hJt i t hta]; exact (hFb i t hta).2.2.1
    have hJs : IsPaperSymplectic (J i t) := by rw [hJt i t hta]; exact hFs i t hta
    have hbnd := restoredFlow_covariance_linear_bound (d i).rawFrame (J i) x t (Sigma i t)
      (uv_rawFrame_orthogonal (d i) t) hJs hJsmall (hIn i t htm)
    simp only [restoredFlow_eq_fundamentalFlow,hrestore i] at hbnd
    have hxB : x∈Icc l b := ⟨hx.1,hx.2.trans hrb.le⟩
    have hsq : ‖W i x‖^2≤A^2 := pow_le_pow_left₀ (norm_nonneg _) (hnorm i x hxB) 2
    have hinner : (3/2:ℝ)*‖J i t-1‖+4*eps t ≤
        ((3/2:ℝ)*uvLinearConstant cK+4)*(η t+eps t) := by
      nlinarith [mul_nonneg hC0 he0]
    calc
      _ ≤ ‖W i x‖^2*((3/2:ℝ)*‖J i t-1‖+4*eps t) := hbnd
      _ ≤ ‖W i x‖^2*(((3/2:ℝ)*uvLinearConstant cK+4)*(η t+eps t)) :=
        mul_le_mul_of_nonneg_left hinner (sq_nonneg _)
      _ ≤ A^2*(((3/2:ℝ)*uvLinearConstant cK+4)*(η t+eps t)) :=
        mul_le_mul_of_nonneg_right hsq (by positivity)
      _ = C*(η t+eps t) := by dsimp [C]; ring
  refine ⟨C,b,hC,hb0,hbound,?_⟩
  intro δ hδ
  have htend : Tendsto (fun t => C*(η t+eps t)) atTop (𝓝 (0:ℝ)) := by
    simpa only [zero_add,mul_zero] using (hη.add heps).const_mul C
  obtain ⟨T,hT⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds hδ))
  refine ⟨max T b,le_max_right T b,?_⟩
  intro i x hx t ht
  exact (hbound i x hx t ((le_max_right T b).trans ht)).trans_lt
    (hT t ((le_max_left T b).trans ht))


/-- Pointwise version of the source channel calculation. Its explicit tail
cutoff and norm hypotheses allow a single cutoff for an entire family. -/
theorem raw_channel_periodic_at (d : UVKernelData) {F W : ℝ → Mat4}
    {xMin cK C0 t : ℝ} (h : UVHypotheses d xMin cK) (hC0 : 1≤C0)
    (hbF : ∀ u≥t, ‖(F u)⁻¹-1‖ ≤ C0*(d.epsOsc u+d.epsRem u))
    (hsmall : ∀ u≥t, ‖(F u)⁻¹-1‖ ≤ 1)
    (htail : ∀ u≥t, W u=restoredFundamental d.rawFrame F u)
    (hW : ∀ u>0, IsPaperSymplectic (W u)) (VE : Mat2) (hVE : VE.PosSemidef)
    (x : ℝ) (hx : 0<x) (htMin : xMin≤t) :
    |flowResponse W x (periodShift d.rInf t)-flowResponse W x t|+
      |Matrix.det (flowNoise W VE x (periodShift d.rInf t))-Matrix.det (flowNoise W VE x t)| ≤
        (8*C0*‖W x‖^2*(1+2*Matrix.det VE*(1+4*‖W x‖^2)))*d.epsUV t ∧
    |Real.sqrt (Matrix.det (flowNoise W VE x (periodShift d.rInf t)))-
      Real.sqrt (Matrix.det (flowNoise W VE x t))| ≤
        (environmentSymplecticEigenvalue VE*(8*C0*‖W x‖^2))*d.epsUV t := by
  have hC : 0≤C0 := by linarith
  have htc : 0<t := h.xMin_pos.trans_le htMin
  let s := periodShift d.rInf t
  have hts : t ≤ s := periodShift_ge h.rInf_ne_zero (h.xMin_pos.le.trans htMin)
  have hsMin : xMin ≤ s := htMin.trans hts
  have hanti : d.epsOsc s+d.epsRem s ≤ d.epsOsc t+d.epsRem t :=
    add_le_add (h.epsOsc_antitone htMin hsMin hts) (h.epsRem_antitone htMin hsMin hts)
  have hFt := hbF t le_rfl
  have hFs := (hbF s hts).trans (mul_le_mul_of_nonneg_left hanti hC)
  have hQt := preparationReducedFlow_norm d W F x t (hsmall t le_rfl)
  have hQs := preparationReducedFlow_norm d W F x s (hsmall s hts)
  have hrot := bsRotation4_inverse_onePeriod h htMin
  have hsum := ordered_rotation_sum_bound (W x) ((F s)⁻¹) ((F t)⁻¹)
    ((bsRotation4 (d.theta s))⁻¹) ((bsRotation4 (d.theta t))⁻¹)
    (orthogonal4_inverse_opNorm (BS4.rotation4_orthogonal _))
    (orthogonal4_inverse_opNorm (BS4.rotation4_orthogonal _))
  have hbracket : ‖(F s)⁻¹-1‖+‖(F t)⁻¹-1‖+
      ‖(bsRotation4 (d.theta s))⁻¹+(bsRotation4 (d.theta t))⁻¹‖  ≤  2*C0*d.epsUV t := by
    have hp := mul_le_mul_of_nonneg_right hC0 (h.epsTurn_nonneg t htMin)
    change ‖(F s)⁻¹-1‖+‖(F t)⁻¹-1‖+
      ‖(bsRotation4 (d.theta s))⁻¹+(bsRotation4 (d.theta t))⁻¹‖  ≤
        2*C0*(d.epsOsc t+d.epsRem t+d.epsTurn t)
    dsimp [s] at *
    nlinarith only [hFt,hFs,hrot,hp,h.epsTurn_nonneg t htMin]
  have hQsum : ‖preparationReducedFlow d W F x s+preparationReducedFlow d W F x t‖  ≤
      2*C0*‖W x‖*d.epsUV t := by
    apply hsum.trans
    calc
      _  ≤  ‖W x‖*(2*C0*d.epsUV t) := mul_le_mul_of_nonneg_left hbracket (norm_nonneg _)
      _ = _ := by ring
  have hdt := preparationReducedFlow_systemDet d W F x t (htail t le_rfl)
  have hds := preparationReducedFlow_systemDet d W F x s (htail s hts)
  have hdet : |flowResponse W x s-flowResponse W x t|  ≤  (8*C0*‖W x‖^2)*d.epsUV t := by
    change |Matrix.det (systemBlock (fundamentalFlow W x s))-
      Matrix.det (systemBlock (fundamentalFlow W x t))| ≤ _
    rw [← hds,← hdt]
    apply (systemDet_antiperiodic_bound _ _).trans
    calc
      _  ≤  (2*‖W x‖+2*‖W x‖)*(2*C0*‖W x‖*d.epsUV t) :=
        mul_le_mul (add_le_add hQs hQt) hQsum (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have htau (u : ℝ) (he : Matrix.det (systemBlock (preparationReducedFlow d W F x u))=
      flowResponse W x u) (hn : ‖preparationReducedFlow d W F x u‖ ≤ 2*‖W x‖) :
      |flowResponse W x u| ≤ 4*‖W x‖^2 := by
    rw [← he]
    have hb := (systemBlock_opNorm_le (preparationReducedFlow d W F x u)).trans hn
    have hd := abs_det_le_opNorm_sq (systemBlock (preparationReducedFlow d W F x u))
    have hsq := pow_le_pow_left₀ (norm_nonneg (systemBlock (preparationReducedFlow d W F x u))) hb 2
    nlinarith only [hd,hsq]
  have hSt : IsPaperSymplectic (fundamentalFlow W x t) :=
    paperSymplectic_mul (hW x hx) (paperSymplectic_inverse (hW t htc))
  have hSs : IsPaperSymplectic (fundamentalFlow W x s) :=
    paperSymplectic_mul (hW x hx) (paperSymplectic_inverse (hW s (htc.trans_le hts)))
  have hy := paper_dilation_noise_difference_bounds hSt hSs hVE (htau t hdt hQt) (htau s hds hQs)
  change |Matrix.det (flowNoise W VE x s)-Matrix.det (flowNoise W VE x t)|  ≤
      2*Matrix.det VE*(1+4*‖W x‖^2)*|flowResponse W x s-flowResponse W x t| ∧
    |Real.sqrt (Matrix.det (flowNoise W VE x s))-Real.sqrt (Matrix.det (flowNoise W VE x t))|  ≤
      environmentSymplecticEigenvalue VE*|flowResponse W x s-flowResponse W x t| at hy
  have henv := hVE.det_nonneg
  constructor
  · calc
      _  ≤  (1+2*Matrix.det VE*(1+4*‖W x‖^2))*|flowResponse W x s-flowResponse W x t| := by
        nlinarith [hy.1]
      _  ≤  (1+2*Matrix.det VE*(1+4*‖W x‖^2))*((8*C0*‖W x‖^2)*d.epsUV t) :=
        mul_le_mul_of_nonneg_left hdet (by positivity)
      _ = _ := by ring
  · apply hy.2.trans
    calc
      _  ≤  environmentSymplecticEigenvalue VE*((8*C0*‖W x‖^2)*d.epsUV t) :=
        mul_le_mul_of_nonneg_left hdet (Real.sqrt_nonneg _)
      _ = _ := by ring



/-- Uniform channel invariants for ANY actual globally normalized solution.
The canonical auxiliary solution is identified by uniqueness on x>0. -/
theorem uv_uniform_L1_channels {ι : Type*} (d : ι → UVKernelData)
    {xMin cK E : ℝ} (hc : 0≤cK) (hE : 0≤E) (h : ∀ i, UVHypotheses (d i) xMin cK)
    (η : ℝ → ℝ) (hη : Tendsto η atTop (𝓝 (0:ℝ)))
    (hdom : ∀ i t, xMin≤t → (d i).epsUV t≤η t)
    (hRaw : ∀ i, LocallyIntegrableOn (d i).rawGenerator (Ioi (0:ℝ)) volume)
    (hG : ∀ i, ∀ᵐ t, 0<t → ((d i).rawGenerator t).transpose*omega4+
      omega4*(d i).rawGenerator t=0)
    (hFinite : ∀ l>0, ∀ b≥l, ∃ M≥0, ∀ i,
      (∫ t in Icc l b, ‖(d i).rawGenerator t‖) ≤ M)
    (VE : ι → Mat2) (hVE : ∀ i, (VE i).PosSemidef) (hDet : ∀ i, Matrix.det (VE i)≤E)
    (W : ι → ℝ → Mat4)
    (hSol : ∀ i, LocallyACMatrixOnIoi (W i) 0 ∧
      (∀ᵐ t, 0<t → HasDerivAt (W i) ((d i).rawGenerator t*W i t) t) ∧
      (∀ t>0, IsPaperSymplectic (W i t)) ∧
      Tendsto (fun t => ((d i).rawFrame t)⁻¹*W i t) atTop (𝓝 (1:Mat4))) :
    ∀ l r : ℝ, 0<l → l≤r → ∃ C b : ℝ, 0≤C ∧ 0<b ∧
      (∀ i x, x∈Icc l r → ∀ t≥b,
        |flowResponse (W i) x (periodShift (d i).rInf t)-flowResponse (W i) x t|+
        |Matrix.det (flowNoise (W i) (VE i) x (periodShift (d i).rInf t))-
          Matrix.det (flowNoise (W i) (VE i) x t)|≤C*η t) ∧
      (∀ δ>0, ∃ T≥b, ∀ i x, x∈Icc l r → ∀ t≥T,
        |flowResponse (W i) x (periodShift (d i).rInf t)-flowResponse (W i) x t|+
        |Matrix.det (flowNoise (W i) (VE i) x (periodShift (d i).rInf t))-
          Matrix.det (flowNoise (W i) (VE i) x t)|<δ) := by
  have hcore i t (ht : xMin≤t) : (d i).epsOsc t+(d i).epsRem t≤η t :=
    (le_add_of_nonneg_right ((h i).epsTurn_nonneg t ht)).trans (hdom i t ht)
  obtain ⟨a,ha,F,W0,hW⟩ := uv_uniform_L1_global d hc h η hη hcore hRaw hG
  have heq i := uv_L1_normalized_global_unique (d i) (hW i).1 (hSol i).1
    (hW i).2.1 (hSol i).2.1 (hG i) (hW i).2.2.2.1 (hSol i).2.2.2
  have hWAC i := (hW i).1
  have hWd i := (hW i).2.1
  have hWs i := (hW i).2.2.1
  have hWt i := (hW i).2.2.2.2.1
  have hFb i := (hW i).2.2.2.2.2.2
  have hC0 := uvLinearConstant_ge_one hc
  have hC0n : 0≤uvLinearConstant cK := (by norm_num : (0:ℝ)≤1).trans hC0
  intro l r hl hlr
  let b := max (a+1) (r+1)
  have hba : a<b := by dsimp [b]; linarith [le_max_left (a+1) (r+1)]
  have hrb : r<b := by dsimp [b]; linarith [le_max_right (a+1) (r+1)]
  have hlb : l≤b := hlr.trans hrb.le
  have hb0 : 0<b := hl.trans_le hlb
  obtain ⟨M,hM,hMass⟩ := hFinite l hl b hlb
  have hnormb i : ‖W0 i b‖≤2 := by
    rw [hWt i b hba]
    have hh := norm_mul_le ((d i).rawFrame b) (F i b)
    rw [orthogonal4_opNorm (uv_rawFrame_orthogonal (d i) b),one_mul] at hh
    exact hh.trans (hFb i b hba).2.2.2.2.1
  have hnorm := ac_hamiltonian_family_norm_bound (fun i => (d i).rawGenerator) W0 hl hlb
    hRaw hMass hWAC hWd hG (fun i => hWs i b hb0) hnormb
  let A := 2*Real.exp M
  let C := 8*uvLinearConstant cK*A^2*(1+2*E*(1+4*A^2))
  have hC : 0≤C := by dsimp [C,A]; positivity
  have hbound : ∀ i x, x∈Icc l r → ∀ t≥b,
      |flowResponse (W i) x (periodShift (d i).rInf t)-flowResponse (W i) x t|+
      |Matrix.det (flowNoise (W i) (VE i) x (periodShift (d i).rInf t))-
        Matrix.det (flowNoise (W i) (VE i) x t)|≤C*η t := by
    intro i x hx t ht
    have hta := hba.trans_le ht
    have ht0 := hb0.trans_le ht
    have hx0 := hl.trans_le hx.1
    have htm := ha.le.trans hta.le
    have hInv : ∀ v≥t, ‖(F i v)⁻¹-1‖≤uvLinearConstant cK*((d i).epsOsc v+(d i).epsRem v) := by
      intro v hv
      obtain ⟨_,_,_,_,_,_,_,hi⟩ := hFb i v (hta.trans_le hv)
      exact hi
    have hsmall : ∀ v≥t, ‖(F i v)⁻¹-1‖≤1 := fun v hv => (hFb i v (hta.trans_le hv)).2.2.2.1
    have hp := (raw_channel_periodic_at (d i) (h i) hC0 hInv hsmall
      (fun v hv => hWt i v (hta.trans_le hv)) (hWs i) (VE i) (hVE i) x hx0 htm).1
    have hsq : ‖W0 i x‖^2≤A^2 := pow_le_pow_left₀ (norm_nonneg _)
      (hnorm i x ⟨hx.1,hx.2.trans hrb.le⟩) 2
    have hdet0 := (hVE i).det_nonneg
    have hprod := mul_le_mul (hDet i)
      (by linarith : 1+4*‖W0 i x‖^2≤1+4*A^2) (by positivity : 0≤1+4*‖W0 i x‖^2) hE
    have hinner : 1+2*Matrix.det (VE i)*(1+4*‖W0 i x‖^2)≤1+2*E*(1+4*A^2) := by nlinarith
    have hpre := mul_le_mul_of_nonneg_left hsq (by positivity : 0≤8*uvLinearConstant cK)
    have hcoef : 8*uvLinearConstant cK*‖W0 i x‖^2*(1+2*Matrix.det (VE i)*(1+4*‖W0 i x‖^2))≤C :=
      mul_le_mul hpre hinner (by positivity) (by positivity)
    have huv0 : 0≤(d i).epsUV t := add_nonneg
      (add_nonneg ((h i).epsOsc_nonneg t htm) ((h i).epsRem_nonneg t htm)) ((h i).epsTurn_nonneg t htm)
    have hbnd := hp.trans (mul_le_mul hcoef (hdom i t htm) huv0 hC)
    have hshift : 0<periodShift (d i).rInf t :=
      ht0.trans_le (periodShift_ge (h i).rInf_ne_zero ht0.le)
    simpa only [flowResponse,flowNoise,fundamentalFlow,heq i x hx0,heq i t ht0,
      heq i (periodShift (d i).rInf t) hshift] using hbnd
  refine ⟨C,b,hC,hb0,hbound,?_⟩
  intro δ hδ
  have htend : Tendsto (fun t => C*η t) atTop (𝓝 (0:ℝ)) := by
    simpa only [mul_zero] using hη.const_mul C
  obtain ⟨T,hT⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds hδ))
  refine ⟨max T b,le_max_right T b,?_⟩
  intro i x hx t ht
  exact (hbound i x hx t ((le_max_right T b).trans ht)).trans_lt
    (hT t ((le_max_left T b).trans ht))

end Mukanov

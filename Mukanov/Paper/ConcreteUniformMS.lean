import Mukanov.MS.UniformParameterBounds
import Mukanov.Paper.ReviewV22Spec
import Mukanov.Paper.GlobalCompletion

/-! The common-envelope theorem instantiated by the literal constant-turn MS
matrices with the manuscript bare-mass convention. Analytic hypotheses are
derived from parameter bounds; independently specified BD modes are identified
with the very same globally normalized family by the proved AC uniqueness. -/
namespace Mukanov
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder

lemma classical_matrix_solution_locallyAC {W K : ℝ → Mat4}
    (hd : ∀ x>0, HasDerivAt W (K x*W x) x) (hK : ContinuousOn K (Ioi 0)) :
    LocallyACMatrixOnIoi W 0 := by
  have hW : ContinuousOn W (Ioi (0:ℝ)) := fun x hx=>(hd x hx).continuousAt.continuousWithinAt
  have hc := hK.mul hW
  intro a b ha hb
  have hi : IntervalIntegrable (fun x=>K x*W x) volume a b :=
    (hc.mono (fun x hx=>positive_of_mem_uIcc ha hb hx)).intervalIntegrable
  apply ac_congr_on ((ac_constant (W a) a b).fun_add (matrixIntervalPrimitive_ac hi))
  intro x hx
  have hx0 := positive_of_mem_uIcc ha hb hx
  have hi0 : IntervalIntegrable (fun t=>K t*W t) volume a x :=
    (hc.mono (fun t ht=>positive_of_mem_uIcc ha hx0 ht)).intervalIntegrable
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht=>hd t (positive_of_mem_uIcc ha hx0 ht)) hi0
  change W a+(∫ u in a..x,K u*W u)=W x
  rw [he]
  abel

lemma ms_global_tail_normalized {r m2 xStar ell : ℝ}
    (hr : r ≠ 0) (he : 0<ell) (hs : ell ≤ xStar) {W : ℝ → Mat4}
    (ht : ∀ t>msTailCutoff r ell,W t=msCanonicalW (m2:=m2) hr he hs t) :
    Tendsto (fun t=>((msUVData r m2 xStar ell).rawFrame t)⁻¹*W t) atTop (𝓝 (1:Mat4)) := by
  apply (msCanonicalF_spec (m2:=m2) hr he hs).1.congr'
  filter_upwards [eventually_gt_atTop (msTailCutoff r ell)] with t hta
  rw [ht t hta]
  change msCanonicalF hr he hs t=((msUVData r m2 xStar ell).rawFrame t)⁻¹*
    ((msUVData r m2 xStar ell).rawFrame t*msCanonicalF hr he hs t)
  rw [← mul_assoc,paperSymplectic_inv_mul (uv_rawFrame_symplectic _ _),one_mul]

/-- Identification with any independently specified raw BD mode, including
final times before the normalization cutoff. No covariance identity is assumed. -/
theorem ms_uniform_solution_identifies_BD {r m2 xStar ell : ℝ}
    (hr : r ≠ 0) (he : 0<ell) (hs : ell ≤ xStar) {W : ℝ → Mat4}
    (hAC : LocallyACMatrixOnIoi W 0)
    (hd : ∀ᵐ t, 0<t → HasDerivAt W (msGenerator t r m2*W t) t)
    (ht : Tendsto (fun t=>((msUVData r m2 xStar ell).rawFrame t)⁻¹*W t) atTop (𝓝 (1:Mat4)))
    {N : ℝ → PositiveModes} (hN : RawPositiveFrequencyBoundary r m2 xStar ell 0 N) :
    ∀ x>0, modeCovariance (N x)=symplecticVacuumCovariance (W x) := by
  obtain ⟨W0,N0,hd0,hs0,ht0,hN0,hcov0,_⟩ := ms_global_boundary_exists (m2:=m2) hr he hs
  have hAC0 := classical_matrix_solution_locallyAC hd0 (msGenerator_continuous r m2)
  have hraw0 : ∀ᵐ t,0<t → HasDerivAt W0
      ((msUVData r m2 xStar ell).rawGenerator t*W0 t) t := by
    filter_upwards with t ht
    simpa only [msUVData_rawGenerator] using hd0 t ht
  have hraw : ∀ᵐ t,0<t → HasDerivAt W
      ((msUVData r m2 xStar ell).rawGenerator t*W t) t := by
    simpa only [msUVData_rawGenerator] using hd
  have hG : ∀ᵐ t,0<t → ((msUVData r m2 xStar ell).rawGenerator t).transpose*omega4+
      omega4*(msUVData r m2 xStar ell).rawGenerator t=0 := by
    filter_upwards with t ht
    simpa only [msUVData_rawGenerator] using msGenerator_hamiltonian t r m2
  have hWW := uv_L1_normalized_global_unique (msUVData r m2 xStar ell) hAC0 hAC hraw0 hraw hG
    (ms_global_tail_normalized hr he hs ht0) ht
  intro x hx
  rw [ms_global_raw_boundary_unique hr he hs hN hN0 x hx,hcov0 x,hWW x hx]

/-- Bounded physical parameters discharge every common coefficient hypothesis
in v22. The free rotations and actual MS primitive are unchanged. There is no
uniform lower bound on nonzero r, and no supplied propagator-norm bound. -/
theorem ms_physical_uniform_state_channel (ι : Type)
    (r bare xStar : ι → ℝ) (ell R M E : ℝ) (he : 0<ell) (hR : 0 ≤ R) (hM : 0 ≤ M) (hE : 0 ≤ E)
    (hr0 : ∀ i,r i ≠ 0) (hr : ∀ i,|r i| ≤ R) (hm : ∀ i,|bare i| ≤ M) (hs : ∀ i,ell ≤ xStar i)
    (Sigma : ι → ℝ → Mat4) (eps : ℝ → ℝ) (VE : ι → Mat2)
    (hIn : ∀ i t,ell ≤ t → ‖Sigma i t-(1/2:ℝ) • (1:Mat4)‖ ≤ eps t)
    (heps : Tendsto eps atTop (𝓝 (0:ℝ))) (hVE : ∀ i,(VE i).PosSemidef)
    (hDet : ∀ i,Matrix.det (VE i) ≤ E) :
    ∃ W : ι → ℝ → Mat4,
      (∀ i, LocallyACMatrixOnIoi (W i) 0 ∧
        (∀ᵐ t,0<t → HasDerivAt (W i) (msGenerator t (r i) ((bare i)^2+(r i)^2)*W i t) t) ∧
        (∀ t>0,IsPaperSymplectic (W i t)) ∧
        Tendsto (fun t=>((msUVData (r i) ((bare i)^2+(r i)^2) (xStar i) ell).rawFrame t)⁻¹*W i t)
          atTop (𝓝 (1:Mat4))) ∧
      (∀ l u : ℝ,0<l → l ≤ u → ∃ C Cσ b : ℝ,0 ≤ C ∧ 0 ≤ Cσ ∧ 0<b ∧
        (∀ i x,x∈Icc l u → ∀ t ≥ b,
          ‖fundamentalFlow (W i) x t*Sigma i t*(fundamentalFlow (W i) x t).transpose-
            symplecticVacuumCovariance (W i x)‖ ≤ Cσ*(msUniformError R (M^2+R^2)/t+eps t) ∧
          |flowResponse (W i) x (periodShift (r i) t)-flowResponse (W i) x t|+
          |Matrix.det (flowNoise (W i) (VE i) x (periodShift (r i) t))-
            Matrix.det (flowNoise (W i) (VE i) x t)| ≤ C*(msUniformError R (M^2+R^2)/t)) ∧
        (∀ δ>0,∃ T ≥ b,∀ i x,x∈Icc l u → ∀ t ≥ T,
          ‖fundamentalFlow (W i) x t*Sigma i t*(fundamentalFlow (W i) x t).transpose-
            symplecticVacuumCovariance (W i x)‖<δ ∧
          |flowResponse (W i) x (periodShift (r i) t)-flowResponse (W i) x t|+
          |Matrix.det (flowNoise (W i) (VE i) x (periodShift (r i) t))-
            Matrix.det (flowNoise (W i) (VE i) x t)|<δ)) := by
  let B := M^2+R^2
  let d i := msUVData (r i) ((bare i)^2+(r i)^2) (xStar i) ell
  have hB : 0 ≤ B := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hmass i : |(bare i)^2+(r i)^2| ≤ B := ms_physical_mass_bound hR hM (hr i) (hm i)
  have hUV i : UVHypotheses (d i) ell (msUniformMultiplier R B ell) :=
    ms_uniform_uv_hypotheses (hr0 i) he (hs i) hR hB (hr i) (hmass i)
  have hdom : ∀ i t,ell ≤ t → (d i).epsUV t ≤ msUniformError R B/t := by
    intro i t ht
    exact ms_uniform_uv_error hR hB (hr i) (hmass i) he (he.trans_le ht)
  have hRaw i := ms_raw_locally_integrable (r i) ((bare i)^2+(r i)^2) (xStar i) ell
  have hG : ∀ i,∀ᵐ t,0<t → ((d i).rawGenerator t).transpose*omega4+omega4*(d i).rawGenerator t=0 := by
    intro i
    filter_upwards with t ht
    simpa only [d,msUVData_rawGenerator] using msGenerator_hamiltonian t (r i) ((bare i)^2+(r i)^2)
  have hFinite : ∀ l>0,∀ b ≥ l,∃ A ≥ 0,∀ i,(∫ t in Icc l b,‖(d i).rawGenerator t‖) ≤ A := by
    intro l hl b hlb
    refine ⟨(b-l)*(1+(1+R)/l+B/l^2),mul_nonneg (sub_nonneg.mpr hlb) (by positivity),?_⟩
    intro i
    simpa only [d,msUVData_rawGenerator] using ms_raw_uniform_mass hR hB (hr i) (hmass i) hl hlb
  have hfull := PaperSpecV22.originalUniformStateChannel_checked ι d ell (msUniformMultiplier R B ell) E
    (fun t=>msUniformError R B/t) eps Sigma VE (ms_uniform_multiplier_nonneg hR hB he) hE hUV
    (inverse_envelope_tendsto _) hdom hRaw hG hFinite hIn heps hVE hDet
  have hri : ∀ r m s e : ℝ,(msUVData r m s e).rInf=r := fun _ _ _ _=>rfl
  simpa only [d,B,hri,msUVData_rawGenerator] using hfull

end Mukanov

import Inflation.Ultraviolet.TailConstruction
import Inflation.Ultraviolet.ContinuousStateChannel

set_option maxHeartbeats 800000

namespace Inflation
open MeasureTheory Set Filter Topology
open scoped Matrix.Norms.L2Operator ComplexOrder

/-- A tail of the actual normalized F controls the same W at any positive
final scale. The extension does not replace its earlier final-time values. -/
theorem raw_state_bound_from_global_tail {d : UVKernelData} {xMin cK a C0 : ℝ}
    (h : UVHypotheses d xMin cK) (ha : 0<a) (hC0 : 0 ≤ C0)
    {F W : ℝ → Mat4} (hf : Tendsto F atTop (𝓝 (1:Mat4)))
    (hW : ∀ t>0,IsPaperSymplectic (W t))
    (ht : ∀ t>a,W t=restoredFundamental d.rawFrame F t)
    (hb : ∃ b≥a,∀ t≥b,‖F t-1‖ ≤ C0*(d.epsOsc t+d.epsRem t))
    (Sigma : ℝ → Mat4) (eps : ℝ → ℝ)
    (hIn : ∀ t≥xMin,‖Sigma t-(1/2:ℝ) • (1:Mat4)‖ ≤ eps t)
    (heps : Tendsto eps atTop (𝓝 (0:ℝ))) (x : ℝ) :
    ∃ C b : ℝ,0 ≤ C ∧ 0<b ∧
      (∀ t≥b,‖fundamentalFlow W x t*Sigma t*(fundamentalFlow W x t).transpose-
        symplecticVacuumCovariance (W x)‖ ≤ C*(d.epsUV t+eps t)) ∧
      Tendsto (fun t => fundamentalFlow W x t*Sigma t*(fundamentalFlow W x t).transpose)
        atTop (𝓝 (symplecticVacuumCovariance (W x))) := by
  let J := fun t => (d.rawFrame t)⁻¹*W t
  have hrestore : restoredFundamental d.rawFrame J=W := by
    funext t
    change d.rawFrame t*((d.rawFrame t)⁻¹*W t)=W t
    rw [← mul_assoc,paperSymplectic_mul_inv (uv_rawFrame_symplectic d t),one_mul]
  have hJtail (t : ℝ) (hta : a<t) : J t=F t := by
    dsimp [J]
    rw [ht t hta]
    change (d.rawFrame t)⁻¹*(d.rawFrame t*F t)=F t
    rw [← mul_assoc,paperSymplectic_inv_mul (uv_rawFrame_symplectic d t),one_mul]
  have hJnorm : Tendsto J atTop (𝓝 (1:Mat4)) := by
    apply hf.congr'
    filter_upwards [eventually_gt_atTop a] with t ht0
    exact (hJtail t ht0).symm
  have hJsym : ∀ t>0,IsPaperSymplectic (J t) := fun t ht0 =>
    paperSymplectic_mul (paperSymplectic_inverse (uv_rawFrame_symplectic d t)) (hW t ht0)
  have hJbound : ∃ b≥(0:ℝ),∀ t≥b,‖J t-1‖ ≤ C0*(d.epsOsc t+d.epsRem t) := by
    obtain ⟨b,hba,hb⟩ := hb
    refine ⟨max b (a+1),le_trans ha.le (hba.trans (le_max_left _ _)),?_⟩
    intro t ht0
    have hta : a<t := by linarith [le_max_right b (a+1)]
    rw [hJtail t hta]
    exact hb t ((le_max_left _ _).trans ht0)
  obtain ⟨C,b,hC,hb,hbound,hlim⟩ := raw_state_bound_of_normalized_tail d h hC0
    hJnorm hJsym hJbound Sigma eps hIn heps x
  simp only [restoredFlow_eq_fundamentalFlow,hrestore] at hbound hlim
  exact ⟨C,b,hC,hb,hbound,hlim⟩

/-- Original UV state/channel theorem with genuinely locally-L1 raw data:
canonical normalized tail, one global locally AC Hamiltonian solution, a.e.
ODE, all-point symplecticity, quantitative state convergence and preparation
periodicity. Auxiliary coefficient measurability and tail smallness are derived. -/
theorem uv_L1_global_state_channel {d : UVKernelData} {xMin cK : ℝ}
    (h : UVHypotheses d xMin cK)
    (hRaw : LocallyIntegrableOn d.rawGenerator (Ioi (0:ℝ)) volume)
    (hHam : ∀ᵐ t,0<t → (d.rawGenerator t).transpose*omega4+omega4*d.rawGenerator t=0) :
    ∃ W : ℝ → Mat4,
      LocallyACMatrixOnIoi W 0 ∧
      (∀ᵐ t,0<t → HasDerivAt W (d.rawGenerator t*W t) t) ∧
      (∀ t>0,IsPaperSymplectic (W t)) ∧
      Tendsto (fun t => (d.rawFrame t)⁻¹*W t) atTop (𝓝 (1:Mat4)) ∧
      (∀ x>0,(covariance4Uncertainty (symplecticVacuumCovariance (W x))).PosSemidef) ∧
      (∀ (Sigma : ℝ → Mat4) (eps : ℝ → ℝ),
        (∀ t≥xMin,‖Sigma t-(1/2:ℝ) • (1:Mat4)‖ ≤ eps t) →
        Tendsto eps atTop (𝓝 (0:ℝ)) → ∀ x>0,
        ∃ C b : ℝ,0 ≤ C ∧ 0<b ∧
          (∀ t≥b,‖fundamentalFlow W x t*Sigma t*(fundamentalFlow W x t).transpose-
            symplecticVacuumCovariance (W x)‖ ≤ C*(d.epsUV t+eps t)) ∧
          Tendsto (fun t => fundamentalFlow W x t*Sigma t*(fundamentalFlow W x t).transpose)
            atTop (𝓝 (symplecticVacuumCovariance (W x)))) ∧
      (∀ VE : Mat2,VE.PosSemidef → ∀ x>0,
        ∃ C : ℝ,0 ≤ C ∧ ∀ᶠ t in atTop,
          |flowResponse W x (periodShift d.rInf t)-flowResponse W x t|+
          |Matrix.det (flowNoise W VE x (periodShift d.rInf t))-Matrix.det (flowNoise W VE x t)| ≤
            C*d.epsUV t) ∧
      (∀ VE : Mat2,IsQuantumCovariance VE → ∀ x>0,∀ t>0,
        (msGaussianCPMatrix (systemBlock (fundamentalFlow W x t))
          (environmentBlock (fundamentalFlow W x t)) VE).PosSemidef) := by
  obtain ⟨a,ha,F,hFAC,hFae,hFsym,hFlim,hFb,hRAC,hRae,hRsym⟩ := uv_L1_tail_exists h hHam
  have ha0 := h.xMin_pos.trans ha
  have hlocal : ∀ b>0,∀ c>0,IntervalIntegrable d.rawGenerator volume b c := by
    intro b hb c hc
    apply (intervalIntegrable_iff' (by finiteness)).mpr
    exact hRaw.integrableOn_compact_subset (fun t ht => positive_of_mem_uIcc hb hc ht) isCompact_uIcc
  obtain ⟨W,hWAC,hWae,hWsym,hWtail⟩ := hamiltonian_L1_global_fundamental ha0 hlocal hHam hRAC hRae hRsym
  have hC0 : 1 ≤ uvLinearConstant cK := by
    unfold uvLinearConstant
    apply le_add_of_nonneg_right
    have hc := h.cK_nonneg
    positivity
  refine ⟨W,hWAC,hWae,hWsym,?_,?_,?_,?_,?_⟩
  · apply hFlim.congr'
    filter_upwards [eventually_gt_atTop a] with t ht
    rw [hWtail t ht]
    change F t=(d.rawFrame t)⁻¹*(d.rawFrame t*F t)
    rw [← mul_assoc,paperSymplectic_inv_mul (uv_rawFrame_symplectic d t),one_mul]
  · intro x hx
    exact symplecticVacuum_uncertainty (hWsym x hx)
  · intro Sigma eps hIn heps x _
    obtain ⟨b,hba,hbb⟩ := hFb
    exact raw_state_bound_from_global_tail h ha0 (le_trans (by norm_num) hC0) hFlim hWsym hWtail
      ⟨b,hba,fun t ht => (hbb t ht).1⟩ Sigma eps hIn heps x
  · intro VE hVE x hx
    obtain ⟨b,hba,hbb⟩ := hFb
    have hp := raw_channel_periodic_of_tail d h hC0 ⟨b,hba,fun t ht => (hbb t ht).2⟩
      hWtail hWsym VE hVE x hx
    refine ⟨8*uvLinearConstant cK*‖W x‖^2*(1+2*Matrix.det VE*(1+4*‖W x‖^2)),?_,?_⟩
    · have hv := hVE.det_nonneg
      have hc : 0 ≤ uvLinearConstant cK := le_trans (by norm_num) hC0
      positivity
    · exact hp.mono (fun _ h => h.1)
  · intro VE hVE x hx t ht
    exact ms_gaussian_cp_of_paperSymplectic
      (paperSymplectic_mul (hWsym x hx) (paperSymplectic_inverse (hWsym t ht))) hVE

end Inflation

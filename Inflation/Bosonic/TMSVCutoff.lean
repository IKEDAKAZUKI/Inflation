import Inflation.Bosonic.RankTwoTrace

/-! Two distinct trace-norm limits for the same unnormalized TMSV cutoffs. -/

noncomputable section
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace
open scoped ComplexOrder ENNReal CStarAlgebra NonUnitalContinuousFunctionalCalculus

/-- Orthogonality of the actual Hilbert cutoff and the discarded source tail. -/
lemma schmidt_cutoff_orthogonal (c : ℕ → ℝ) (hc : Summable c) (hn : ∀ k,0≤c k) (K : ℕ) :
    inner ℂ (schmidtVector (truncateSchmidt c K))
      (schmidtVector c-schmidtVector (truncateSchmidt c K))=0 := by
  have ht := truncate_schmidt_summable c K
  have htn := truncate_schmidt_nonneg c hn K
  have he : ∀ k∈Finset.range K,inner ℂ ((c k : ℂ) • ket (k,k))
      (schmidtVector c-schmidtVector (truncateSchmidt c K))=0 := by
    intro k hk
    rw [inner_smul_left,inner_sub_right,ket_inner,ket_inner,
      schmidt_vector_coefficient c hc hn,schmidt_vector_coefficient _ ht htn]
    simp [truncateSchmidt,Finset.mem_range.mp hk]
  nth_rw 1 [schmidt_truncation_vector c K]
  rw [sum_inner]
  exact Finset.sum_eq_zero he

/-- The discarded actual Hilbert vector has exact norm lambda^K. -/
theorem tmsv_cutoff_vector_tail {lam : ℝ} (h0 : 0≤lam) (h1 : lam<1) (K : ℕ) :
    ‖schmidtVector (tmsvCoefficient lam)-
      schmidtVector (truncateSchmidt (tmsvCoefficient lam) K)‖=lam^K := by
  let psi := schmidtVector (tmsvCoefficient lam)
  let u := schmidtVector (truncateSchmidt (tmsvCoefficient lam) K)
  let v := psi-u
  have hc := (tmsv_coefficient_sum h0 h1).summable
  have hn := tmsv_coefficient_nonneg h0
  have hov : inner ℂ u v=0 := schmidt_cutoff_orthogonal _ hc hn K
  have he : u+v=psi := by dsimp [v];abel
  have hpsi : ‖psi‖=1 := (tmsv_state_normalized h0 h1).1
  have hu : ‖u‖^2=1-lam^(2*K) := by
    have ht := tmsv_truncation_trace h0 h1 K
    rw [schmidtDensity,rank_one_trace] at ht
    exact_mod_cast ht
  have hs := norm_add_sq (𝕜:=ℂ) u v
  rw [he,hpsi,hov] at hs
  have hv : ‖v‖^2=(lam^K)^2 := by
    have hpow : lam^(2*K)=(lam^K)^2 := by rw [Nat.mul_comm,pow_mul]
    simp only [one_pow,RCLike.zero_re,mul_zero,add_zero] at hs
    rw [hpow] at hu
    linarith
  have hp : 0≤lam^K := pow_nonneg h0 K
  change ‖v‖=lam^K
  nlinarith [norm_nonneg v]

/-- The source state and its unnormalized cutoff converge in trace norm,
SEPARATELY from their partial transposes. This is the missing first limit. -/
theorem tmsv_density_cutoff_trace_bound {lam : ℝ} (h0 : 0≤lam) (h1 : lam<1) (K : ℕ) :
    IsFockTraceClass (schmidtDensity (tmsvCoefficient lam)-
      schmidtDensity (truncateSchmidt (tmsvCoefficient lam) K)) ∧
    fockTraceNorm (schmidtDensity (tmsvCoefficient lam)-
      schmidtDensity (truncateSchmidt (tmsvCoefficient lam) K))≤2*lam^K := by
  let psi := schmidtVector (tmsvCoefficient lam)
  let u := schmidtVector (truncateSchmidt (tmsvCoefficient lam) K)
  let v := psi-u
  have he : u+v=psi := by dsimp [v];abel
  have hc := (tmsv_coefficient_sum h0 h1).summable
  have hn := tmsv_coefficient_nonneg h0
  have hov : inner ℂ u v=0 := schmidt_cutoff_orthogonal _ hc hn K
  have hnorm : ‖u+v‖=1 := he ▸ (tmsv_state_normalized h0 h1).1
  have h := normalized_orthogonal_cutoff_bound u v hov hnorm
  have hv : ‖v‖=lam^K := tmsv_cutoff_vector_tail h0 h1 K
  simpa only [rankTwoDifference,he,hv,schmidtDensity] using h

/-- Both source-domain limits, retaining the stronger geometric PT constant. -/
theorem tmsv_density_and_PT_cutoff_limits {lam : ℝ} (h0 : 0≤lam) (h1 : lam<1) :
    Tendsto (fun K=>fockTraceNorm (schmidtDensity (tmsvCoefficient lam)-
      schmidtDensity (truncateSchmidt (tmsvCoefficient lam) K))) atTop (𝓝 0) ∧
    Tendsto (fun K=>fockTraceNorm (schmidtPartialTranspose (tmsvCoefficient lam)-
      schmidtPartialTranspose (truncateSchmidt (tmsvCoefficient lam) K))) atTop (𝓝 0) := by
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1
  constructor
  · have hb : Tendsto (fun K : ℕ=>2*lam^K) atTop (𝓝 (0:ℝ)) := by
      simpa using tendsto_const_nhds.mul hp
    exact squeeze_zero (fun K=>fock_trace_norm_nonneg _) (fun K=>(tmsv_density_cutoff_trace_bound h0 h1 K).2) hb
  · have hb : Tendsto (fun K : ℕ=>2*((1+lam)/(1-lam))*lam^K) atTop (𝓝 (0:ℝ)) := by
      simpa using tendsto_const_nhds.mul hp
    exact squeeze_zero (fun K=>fock_trace_norm_nonneg _) (fun K=>(tmsv_partial_transpose_truncation_exact h0 h1 K).2.2) hb

end Inflation.Bosonic

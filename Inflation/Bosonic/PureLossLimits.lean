import Inflation.Bosonic.PureLossTMSV

/-! Endpoint channels and the two actual trace-norm cutoff limits. The
cutoffs retain their original missing probability, with no renormalization. -/
noncomputable section
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace
open scoped ComplexOrder ENNReal

lemma pure_loss_one_weight (a ell : ℕ) :
    pureLossWeight 1 (a+ell) ell=if ell=0 then 1 else 0 := by
  by_cases h : ell=0
  · simp [pureLossWeight,h]
  · simp [pureLossWeight,h]

lemma pure_loss_zero_weight (a ell : ℕ) :
    pureLossWeight 0 (a+ell) ell=if a=0 then 1 else 0 := by
  by_cases h : a=0
  · simp [pureLossWeight,h]
  · simp [pureLossWeight,h]

namespace FockTraceClass

/-- Transmission one is the identity on ALL trace-class inputs/references. -/
theorem pure_loss_one {κ : Type*} (T : FockTraceClass (ℕ × κ)) :
    pureLoss 1 (by norm_num) (by norm_num) T=T := by
  apply Subtype.ext
  apply operator_ext_ket
  rintro ⟨b,s⟩
  apply lp.ext
  funext p
  rcases p with ⟨a,r⟩
  have h := (pure_loss_coefficient 1 (by norm_num) (by norm_num) T a b r s).tsum_eq.symm
  rw [tsum_eq_single 0] at h
  · simpa [pureLossWeight,ket_inner] using h
  · intro ell hell
    simp [pure_loss_one_weight,hell]

/-- Transmission zero resets the system and retains the ACTUAL reference
marginal. This is distinct from the rank-one singular response problem. -/
theorem pure_loss_zero_coefficient {κ : Type*} (T : FockTraceClass (ℕ × κ)) (a b : ℕ) (r s : κ) :
    inner ℂ (ket (a,r)) ((pureLoss 0 (by norm_num) (by norm_num) T).val (ket (b,s)))=
      if a=0 ∧ b=0 then ∑' ell : ℕ,inner ℂ (ket (ell,r)) (T.val (ket (ell,s))) else 0 := by
  have h := (pure_loss_coefficient 0 (by norm_num) (by norm_num) T a b r s).tsum_eq.symm
  rw [h]
  simp only [pure_loss_zero_weight]
  by_cases ha : a=0 <;> by_cases hb : b=0 <;> simp [ha,hb]

def tmsvLossCutoffInput (lam : ℝ) (K : ℕ) : FockTraceClass (ℕ × ℕ) :=
  schmidtInput (truncateSchmidt (tmsvCoefficient lam) K)

def tmsvLossCutoffPT (lam : ℝ) (h0 : 0 ≤ lam) (K : ℕ) : FockTraceClass (ℕ × ℕ) :=
  schmidtPT (truncateSchmidt (tmsvCoefficient lam) K) (truncate_schmidt_summable _ _)
    (truncate_schmidt_nonneg _ (tmsv_coefficient_nonneg h0) K)

/-- The two output errors arise from TWO separately controlled inputs. -/
theorem tmsv_loss_two_cutoff_bounds {eta lam : ℝ} (he0 : 0 ≤ eta) (he1 : eta ≤ 1)
    (h0 : 0 ≤ lam) (h1 : lam<1) (K : ℕ) :
    trace (tmsvLossCutoffInput lam K)=((1-lam^(2*K):ℝ):ℂ) ∧
    HasReferencePartialTranspose (pureLoss eta he0 he1 (tmsvLossCutoffInput lam K)).val
      (pureLoss eta he0 he1 (tmsvLossCutoffPT lam h0 K)).val ∧
    ‖tmsvLossOutput eta he0 he1 lam-pureLoss eta he0 he1 (tmsvLossCutoffInput lam K)‖ ≤ 2*lam^K ∧
    ‖tmsvLossOutputPT eta he0 he1 lam h0 h1-pureLoss eta he0 he1 (tmsvLossCutoffPT lam h0 K)‖ ≤
      2*((1+lam)/(1-lam))*lam^K := by
  refine ⟨tmsv_truncation_trace h0 h1 K,?_,?_,?_⟩
  · apply pure_loss_partial_transpose he0 he1
    exact schmidt_partial_transpose_correct _ (truncate_schmidt_summable _ _)
      (truncate_schmidt_nonneg _ (tmsv_coefficient_nonneg h0) K)
  · have h := pure_loss_norm_le eta he0 he1 (tmsvLossInput lam-tmsvLossCutoffInput lam K)
    simp only [map_sub] at h
    exact h.trans (tmsv_density_cutoff_trace_bound h0 h1 K).2
  · have h := pure_loss_norm_le eta he0 he1 (tmsvLossInputPT lam h0 h1-tmsvLossCutoffPT lam h0 K)
    simp only [map_sub] at h
    exact h.trans (tmsv_partial_transpose_truncation_exact h0 h1 K).2.2

theorem tmsv_loss_two_cutoff_limits {eta lam : ℝ} (he0 : 0 ≤ eta) (he1 : eta ≤ 1)
    (h0 : 0 ≤ lam) (h1 : lam<1) :
    Tendsto (fun K=>pureLoss eta he0 he1 (tmsvLossCutoffInput lam K)) atTop
      (𝓝 (tmsvLossOutput eta he0 he1 lam)) ∧
    Tendsto (fun K=>pureLoss eta he0 he1 (tmsvLossCutoffPT lam h0 K)) atTop
      (𝓝 (tmsvLossOutputPT eta he0 he1 lam h0 h1)) := by
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1
  have hb1 : Tendsto (fun K : ℕ=>2*lam^K) atTop (𝓝 (0:ℝ)) := by simpa using hp.const_mul 2
  have hb2 : Tendsto (fun K : ℕ=>2*((1+lam)/(1-lam))*lam^K) atTop (𝓝 (0:ℝ)) := by
    simpa using hp.const_mul (2*((1+lam)/(1-lam)))
  constructor
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero (fun K=>norm_nonneg _) (fun K=>by
      simpa only [norm_sub_rev] using (tmsv_loss_two_cutoff_bounds he0 he1 h0 h1 K).2.2.1) hb1
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero (fun K=>norm_nonneg _) (fun K=>by
      simpa only [norm_sub_rev] using (tmsv_loss_two_cutoff_bounds he0 he1 h0 h1 K).2.2.2) hb2

/-- The concrete source parameter n is tied to the same input density,
not to an unrelated entangled state picked for the witness. -/
theorem source_tmsv_loss_npt (n eta : ℝ) (hn : 0<n) (he0 : 0<eta) (he1 : eta ≤ 1) :
    ∃ S : FockTraceClass (ℕ × ℕ),
      HasReferencePartialTranspose (pureLossDensity eta he0.le he1 (sourceTMSV n hn)).operator S.val ∧
      IsSelfAdjoint S.val ∧ trace S=1 ∧ ¬0 ≤ S.val ∧ 0<Real.log ‖S‖ := by
  obtain ⟨h0,h1⟩ := tmsv_parameter_range hn
  let S := tmsvLossOutputPT eta he0.le he1 (tmsvParameter n) h0.le h1
  have hdom := tmsv_loss_output_domain he0.le he1 h0.le h1
  have hneg := tmsv_loss_npt_log_positive he0 he1 h0 h1
  exact ⟨S,hdom.2.2.1,hdom.2.2.2.1,hdom.2.2.2.2,hneg.1,hneg.2⟩

end FockTraceClass
end Inflation.Bosonic

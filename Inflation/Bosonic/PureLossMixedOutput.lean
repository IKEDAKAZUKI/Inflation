import Inflation.Bosonic.PureLossLimits
import Inflation.Bosonic.MixedCovariance

/-! The noisy output is genuinely mixed for 0<eta<1. Reset and identity
remain distinct endpoints, and the actual PT logarithm is zero exactly at reset.
This file does not assume a Gaussian covariance formula for a mixed output. -/
noncomputable section
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace
open scoped ComplexOrder ENNReal
namespace FockTraceClass

lemma tmsv_loss_density_minor {eta lam : ℝ} (he0 : 0 ≤ eta) (he1 : eta ≤ 1)
    (h0 : 0 ≤ lam) (h1 : lam<1) :
    let T := (tmsvLossOutput eta he0 he1 lam).val
    inner ℂ (ket (0,0)) (T (ket (0,0)))=((1-lam^2:ℝ):ℂ) ∧
    inner ℂ (ket (0,1)) (T (ket (0,1)))=(((1-lam^2)*lam^2*(1-eta):ℝ):ℂ) ∧
    inner ℂ (ket (0,0)) (T (ket (0,1)))=0 := by
  have hpt := (tmsv_loss_output_domain he0 he1 h0 h1).2.2.1
  have hc := (tmsv_coefficient_sum h0 h1).summable
  have hn := tmsv_coefficient_nonneg h0
  have hs := Real.sq_sqrt (by nlinarith : 0 ≤ 1-lam^2)
  refine ⟨?_,?_,?_⟩
  · rw [← hpt 0 0 0 0]
    change inner ℂ (ket (0,0)) ((pureLoss eta he0 he1 (schmidtPT _ hc hn)).val (ket (0,0)))=_
    rw [pure_loss_schmidt_pt_coefficient he0 he1 _ hc hn]
    norm_num [pureLossWeight,tmsvCoefficient]
    norm_cast
    simpa only [← sq] using hs
  · rw [← hpt 0 0 1 1]
    exact (tmsv_loss_pt_two_ket_block he0 he1 h0 h1).1
  · rw [← hpt 0 0 1 0]
    change inner ℂ (ket (0,1)) ((pureLoss eta he0 he1 (schmidtPT _ hc hn)).val (ket (0,0)))=0
    rw [pure_loss_schmidt_pt_coefficient he0 he1 _ hc hn]
    norm_num

/-- An actual positive 2x2 minor has positive determinant; no pure vector
can represent this output. This includes every strictly noisy transmission. -/
theorem tmsv_loss_output_not_rank_one {eta lam : ℝ} (he0 : 0<eta) (he1 : eta<1)
    (h0 : 0<lam) (h1 : lam<1) (psi : FockSpace (ℕ × ℕ)) :
    (tmsvLossOutput eta he0.le he1.le lam).val ≠ rankOne ℂ psi psi := by
  intro heq
  obtain ⟨hd0,hd1,hcross⟩ := tmsv_loss_density_minor he0.le he1.le h0.le h1
  rw [heq,rank_one_diagonal] at hd0 hd1
  rw [heq,rankOne_apply,inner_smul_right,ket_inner,inner_ket] at hcross
  have hs : 0<1-lam^2 := by nlinarith
  have hn0 : psi (0,0) ≠ 0 := by
    intro hzero
    simp only [hzero,norm_zero,zero_pow (by decide : (2:ℕ)≠0),Complex.ofReal_zero] at hd0
    have hh := congrArg Complex.re hd0
    simp only [Complex.zero_re,Complex.ofReal_re] at hh
    linarith
  have hn1 : psi (0,1) ≠ 0 := by
    intro hzero
    simp only [hzero,norm_zero,zero_pow (by decide : (2:ℕ)≠0),Complex.ofReal_zero] at hd1
    have hh := congrArg Complex.re hd1
    simp only [Complex.zero_re,Complex.ofReal_re] at hh
    have hp : 0<(1-lam^2)*lam^2*(1-eta) := by positivity
    linarith
  exact (mul_ne_zero (star_ne_zero.mpr hn1) hn0) hcross

/-- The existing pure-covariance predicate is correctly rejected for the
noisy output; the new mixed-state predicate must be used for later moments. -/
theorem tmsv_loss_output_not_pure_covariance {eta lam : ℝ} (he0 : 0<eta) (he1 : eta<1)
    (h0 : 0<lam) (h1 : lam<1) (V : (Fin 2 × Fin 2) → (Fin 2 × Fin 2) → ℝ) :
    ¬ HasPureFockCovariance (tmsvLossOutput eta he0.le he1.le lam).val V := by
  rintro ⟨psi,R,hpsi,_⟩
  exact tmsv_loss_output_not_rank_one he0 he1 h0 h1 psi hpsi

def resetTMSVWeight (lam : ℝ) (p : ℕ × ℕ) : ℝ := if p.1=0 then tmsvCoefficient lam p.2^2 else 0

lemma reset_tmsv_weight_summable {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam<1) : Summable (resetTMSVWeight lam) := by
  have hs : Summable (fun a : ℕ=>if a=0 then (1:ℝ) else 0) := (hasSum_ite_eq 0 (1:ℝ)).summable
  have ht := (tmsv_coefficient_square_sum h0 h1).summable
  have hp := summable_mul_of_summable_norm hs.norm ht.norm
  change Summable (fun p : ℕ × ℕ=>if p.1=0 then tmsvCoefficient lam p.2^2 else 0)
  simpa only [ite_mul,one_mul,zero_mul] using hp

lemma reset_tmsv_weight_nonneg (lam : ℝ) (p : ℕ × ℕ) : 0 ≤ resetTMSVWeight lam p := by
  unfold resetTMSVWeight
  split_ifs <;> positivity

/-- At reset, the actual output PT is a positive diagonal vacuum/thermal
product. It is not merely declared positive from the Gaussian matrix test. -/
theorem tmsv_loss_zero_pt {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam<1) :
    (tmsvLossOutputPT 0 (by norm_num) (by norm_num) lam h0 h1).val=
      diagonalOperator (resetTMSVWeight lam) := by
  apply operator_ext_ket
  rintro ⟨b,s⟩
  apply lp.ext
  funext p
  rcases p with ⟨a,r⟩
  rw [← ket_inner,diagonal_operator_ket _ (reset_tmsv_weight_summable h0 h1) (reset_tmsv_weight_nonneg lam),
    lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,ket_apply]
  have hc := (tmsv_coefficient_sum h0 h1).summable
  have hn := tmsv_coefficient_nonneg h0
  change inner ℂ (ket (a,r)) ((pureLoss 0 (by norm_num) (by norm_num) (schmidtPT _ hc hn)).val (ket (b,s)))=_
  rw [pure_loss_schmidt_pt_coefficient]
  by_cases h : a ≤ s ∧ b+(s-a)=r
  · have hwS := pure_loss_zero_weight a (s-a)
    rw [Nat.add_sub_of_le h.1] at hwS
    have hwR := pure_loss_zero_weight b (s-a)
    rw [h.2] at hwR
    rw [if_pos h,hwS,hwR]
    by_cases ha : a=0 <;> by_cases hb : b=0 <;>
      simp_all [resetTMSVWeight,Prod.mk.injEq,pow_two] <;> aesop
  · rw [if_neg h]
    by_cases hsame : (b,s)=(a,r)
    · have hba : b=a := congrArg Prod.fst hsame
      have hsr : s=r := congrArg Prod.snd hsame
      have hb : b≠0 := by intro hb;apply h;omega
      simp [resetTMSVWeight,hb,hsame]
    · simp [hsame]

/-- Qualitative log-negativity zero test for THIS actual noisy channel
family. No all-Gaussian EB theorem or spectral formula is used. -/
theorem tmsv_loss_log_zero_iff {eta lam : ℝ} (he0 : 0 ≤ eta) (he1 : eta ≤ 1)
    (h0 : 0<lam) (h1 : lam<1) :
    Real.log ‖tmsvLossOutputPT eta he0 he1 lam h0.le h1‖=0 ↔ eta=0 := by
  constructor
  · intro hz
    by_contra he
    have hpos := tmsv_loss_npt_log_positive (lt_of_le_of_ne he0 (Ne.symm he)) he1 h0 h1
    linarith [hpos.2]
  · intro he
    subst eta
    have hp : 0 ≤ (tmsvLossOutputPT 0 he0 he1 lam h0.le h1).val := by
      rw [tmsv_loss_zero_pt]
      exact diagonal_operator_nonneg _ (reset_tmsv_weight_summable h0.le h1) (reset_tmsv_weight_nonneg lam)
    have hd := tmsv_loss_output_domain he0 he1 h0.le h1
    exact (selfadjoint_trace_one_log_norm _ hd.2.2.2.1
      (tmsvLossOutputPT 0 he0 he1 lam h0.le h1).property hd.2.2.2.2).2.1.mpr hp

end FockTraceClass
end Inflation.Bosonic

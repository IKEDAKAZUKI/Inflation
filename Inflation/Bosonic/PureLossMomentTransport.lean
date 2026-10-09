import Inflation.Bosonic.PureLossMomentWeights

/-! Absolute convergence and Fubini for weighted actual Kraus coefficients.
These analytic lemmas connect the channel, not an assigned matrix, to moments. -/
noncomputable section
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace
open scoped ComplexOrder ENNReal

def pureLossComplexLift {κ : Type*} (eta : ℝ) (f : ℕ × κ → ℂ)
    (p : (ℕ × κ) × ℕ) : ℂ :=
  (pureLossWeight eta (p.1.1+p.2) p.2^2:ℝ)*f (p.1.1+p.2,p.1.2)

lemma pure_loss_complex_lift_summable {κ : Type*} {eta : ℝ}
    (h0 : 0≤eta) (h1 : eta≤1) (f : ℕ × κ → ℂ) (hf : Summable f) :
    Summable (pureLossComplexLift eta f) := by
  have hn := pure_loss_lift_summable h0 h1 (fun p=>‖f p‖) (fun p=>norm_nonneg _) hf.norm
  change Summable (fun p : (ℕ × κ) × ℕ=>pureLossWeight eta (p.1.1+p.2) p.2^2*‖f (p.1.1+p.2,p.1.2)‖) at hn
  apply Summable.of_norm
  simpa only [pureLossComplexLift,pureLossLift,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_pow,sq_abs] using hn

theorem pure_loss_complex_lift_hasSum {κ : Type*} {eta : ℝ}
    (h0 : 0≤eta) (h1 : eta≤1) (f : ℕ × κ → ℂ) (hf : Summable f) :
    HasSum (pureLossComplexLift eta f) (∑' p,f p) := by
  let g : (Σ p : ℕ × κ,Fin (p.1+1)) → ℂ :=
    fun p=>(pureLossWeight eta p.1.1 p.2^2:ℝ)*f p.1
  have hg : Summable g := (pureLossIndexEquiv κ).summable_iff.mp
    (pure_loss_complex_lift_summable h0 h1 f hf)
  have hfiber : ∀ p : ℕ × κ,HasSum (fun ell : Fin (p.1+1)=>g ⟨p,ell⟩) (f p) := by
    intro p
    have hw : (∑ ell : Fin (p.1+1),(pureLossWeight eta p.1 ell^2:ℝ):ℂ)=1 := by
      exact_mod_cast pure_loss_weight_sum_fin h0 h1 p.1
    have hs : (∑ ell : Fin (p.1+1),g ⟨p,ell⟩)=f p := by
      simp only [g,← Finset.sum_mul,← Complex.ofReal_sum,hw,one_mul]
    exact hs ▸ hasSum_fintype (fun ell : Fin (p.1+1)=>g ⟨p,ell⟩)
  have hs := HasSum.sigma_of_hasSum hf.hasSum hfiber hg
  exact (pureLossIndexEquiv κ).hasSum_iff.mpr hs

/-- Output rows are summed only after absolute double-summability is known. -/
theorem pure_loss_complex_fiber_sum {κ : Type*} {eta : ℝ}
    (h0 : 0≤eta) (h1 : eta≤1) (f g : ℕ × κ → ℂ) (c : ℂ) (hf : Summable f)
    (hg : ∀ p,HasSum (fun ell=>c*pureLossComplexLift eta f (p,ell)) (g p)) :
    HasSum g (c*∑' p,f p) :=
  ((pure_loss_complex_lift_hasSum h0 h1 f hf).mul_left c).prod_fiberwise hg

/-- Coefficient chart with finitely many lowering legs and reference weights. -/
def lossMomentSummand (T : FockOperator (ℕ × ℕ)) (a b : ℕ)
    (r s : ℕ → ℕ) (h : ℕ → ℝ) (p : ℕ × ℕ) : ℂ :=
  (photonLoweringWeight p.1 a*photonLoweringWeight p.1 b*h p.2:ℝ)*
    inner ℂ (ket (p.1+a,r p.2)) (T (ket (p.1+b,s p.2)))

namespace FockTraceClass

/-- General exact moment transport from the literal infinite Kraus channel.
Existence of the input series is retained as a domain hypothesis. -/
theorem pure_loss_moment_series (eta : ℝ) (h0 : 0≤eta) (h1 : eta≤1)
    (T : FockTraceClass (ℕ × ℕ)) (a b : ℕ) (r s : ℕ → ℕ) (h : ℕ → ℝ)
    (z : ℂ) (hz : HasSum (lossMomentSummand T.val a b r s h) z) :
    HasSum (lossMomentSummand (pureLoss eta h0 h1 T).val a b r s h)
      ((Real.sqrt eta:ℂ)^(a+b)*z) := by
  have hout := pure_loss_complex_fiber_sum h0 h1 (lossMomentSummand T.val a b r s h)
    (lossMomentSummand (pureLoss eta h0 h1 T).val a b r s h)
    ((Real.sqrt eta:ℂ)^(a+b)) hz.summable ?_
  · simpa only [hz.tsum_eq] using hout
  intro p
  have hk := (pure_loss_coefficient eta h0 h1 T (p.1+a) (p.1+b) (r p.2) (s p.2)).mul_left
    ((photonLoweringWeight p.1 a*photonLoweringWeight p.1 b*h p.2:ℝ):ℂ)
  convert! hk using 1
  funext ell
  have hw := congrArg (fun x : ℝ=>(x:ℂ)) (pure_loss_paired_lowering_weights h0 h1 p.1 a b ell)
  have ha : p.1+a+ell=p.1+ell+a := by omega
  have hb : p.1+b+ell=p.1+ell+b := by omega
  simp only [lossMomentSummand,pureLossComplexLift]
  push_cast at hw ⊢
  rw [ha,hb] at hw ⊢
  linear_combination -(h p.2:ℂ)*inner ℂ (ket (p.1+ell+a,r p.2))
    (T.val (ket (p.1+ell+b,s p.2)))*hw

end FockTraceClass
end Inflation.Bosonic

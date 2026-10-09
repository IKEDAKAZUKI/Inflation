import Inflation.Bosonic.FiniteEnergyQuadratures
import Inflation.Bosonic.PureLossLimits

/-! Finite-energy preservation by the ACTUAL infinite pure-loss channel.
Nonnegative weighted sums are controlled before rearrangement; trace-norm
convergence alone is not asserted to preserve unbounded moments. -/
noncomputable section
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace
open scoped ComplexOrder ENNReal

def pureLossLift {κ : Type*} (eta : ℝ) (f : ℕ × κ → ℝ) (p : (ℕ × κ) × ℕ) : ℝ :=
  pureLossWeight eta (p.1.1+p.2) p.2^2*f (p.1.1+p.2,p.1.2)

lemma pure_loss_lift_nonneg {κ : Type*} (eta : ℝ) (f : ℕ × κ → ℝ) (hf : ∀ p,0≤f p)
    (p : (ℕ × κ) × ℕ) : 0≤pureLossLift eta f p := mul_nonneg (sq_nonneg _) (hf _)

/-- Binomial normalization applies to every nonnegative input weight. -/
lemma pure_loss_lift_extended {κ : Type*} {eta : ℝ} (h0 : 0≤eta) (h1 : eta≤1)
    (f : ℕ × κ → ℝ) (hf : ∀ p,0≤f p) :
    (∑' p,ENNReal.ofReal (pureLossLift eta f p))=∑' p,ENNReal.ofReal (f p) := by
  let g : (Σ p : ℕ × κ,Fin (p.1+1)) → ℝ≥0∞ := fun p=>
    ENNReal.ofReal (pureLossWeight eta p.1.1 p.2^2*f p.1)
  change (∑' p,g (pureLossIndexEquiv κ p))=∑' p,ENNReal.ofReal (f p)
  rw [(pureLossIndexEquiv κ).tsum_eq g,ENNReal.tsum_sigma']
  apply tsum_congr
  intro p
  change (∑' ell : Fin (p.1+1),ENNReal.ofReal (pureLossWeight eta p.1 ell^2*f p))=
    ENNReal.ofReal (f p)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun ell=>mul_nonneg (sq_nonneg _) (hf p))
    (hasSum_fintype _).summable,tsum_fintype,← Finset.sum_mul,pure_loss_weight_sum_fin h0 h1,one_mul]

lemma pure_loss_lift_summable {κ : Type*} {eta : ℝ} (h0 : 0≤eta) (h1 : eta≤1)
    (f : ℕ × κ → ℝ) (hf : ∀ p,0≤f p) (hs : Summable f) : Summable (pureLossLift eta f) := by
  apply (nonnegative_tsum_finite_iff _ (pure_loss_lift_nonneg eta f hf)).mp
  rw [pure_loss_lift_extended h0 h1 f hf]
  exact hs.tsum_ofReal_ne_top

theorem pure_loss_lift_sum {κ : Type*} {eta : ℝ} (h0 : 0≤eta) (h1 : eta≤1)
    (f : ℕ × κ → ℝ) (hf : ∀ p,0≤f p) (hs : Summable f) :
    (∑' p,pureLossLift eta f p)=∑' p,f p := by
  have hl := pure_loss_lift_summable h0 h1 f hf hs
  have he := pure_loss_lift_extended h0 h1 f hf
  rw [← ENNReal.ofReal_tsum_of_nonneg (pure_loss_lift_nonneg eta f hf) hl,
    ← ENNReal.ofReal_tsum_of_nonneg hf hs] at he
  have hn1 : 0≤∑' p,pureLossLift eta f p := tsum_nonneg (pure_loss_lift_nonneg eta f hf)
  have hn2 : 0≤∑' p,f p := tsum_nonneg hf
  have hr := congrArg ENNReal.toReal he
  simpa only [ENNReal.toReal_ofReal hn1,ENNReal.toReal_ofReal hn2] using hr

namespace FockTraceClass

lemma pure_loss_diagonal_sum {κ : Type*} (eta : ℝ) (h0 : 0≤eta) (h1 : eta≤1)
    (T : FockTraceClass (ℕ × κ)) (p : ℕ × κ) :
    HasSum (fun ell=>pureLossWeight eta (p.1+ell) ell^2*fockDiagonal T.val (p.1+ell,p.2))
      (fockDiagonal (pureLoss eta h0 h1 T).val p) := by
  have h := Complex.reCLM.hasSum (pure_loss_coefficient eta h0 h1 T p.1 p.1 p.2 p.2)
  simpa only [Complex.reCLM_apply,fockDiagonal,pow_two,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_mul,sub_zero,add_zero] using h

/-- The vacuum-offset total oscillator energy does not increase. The proof
uses positive double sums, not continuity of an unbounded observable. -/
theorem pure_loss_energy_bound (eta : ℝ) (h0 : 0≤eta) (h1 : eta≤1)
    (T : FockTraceClass (ℕ × ℕ)) (hp : 0≤T.val) (he : HasFiniteFockEnergy T.val) :
    HasFiniteFockEnergy (pureLoss eta h0 h1 T).val ∧
    (∑' p,fockEnergyWeight p*fockDiagonal (pureLoss eta h0 h1 T).val p)≤
      ∑' p,fockEnergyWeight p*fockDiagonal T.val p := by
  let f := fun p=>fockEnergyWeight p*fockDiagonal T.val p
  have hf : ∀ p,0≤f p := fun p=>mul_nonneg (fock_energy_weight_nonneg p) (fock_diagonal_nonneg hp p)
  let b := fun p : (ℕ × ℕ) × ℕ=>fockEnergyWeight p.1*
    (pureLossWeight eta (p.1.1+p.2) p.2^2*fockDiagonal T.val (p.1.1+p.2,p.1.2))
  have hb : ∀ p,0≤b p := fun p=>mul_nonneg (fock_energy_weight_nonneg p.1)
    (mul_nonneg (sq_nonneg _) (fock_diagonal_nonneg hp _))
  have hu := pure_loss_lift_summable h0 h1 f hf he
  have hle : ∀ p,b p≤pureLossLift eta f p := by
    rintro ⟨⟨a,r⟩,ell⟩
    have hw : fockEnergyWeight (a,r)≤fockEnergyWeight (a+ell,r) := by
      simp only [fockEnergyWeight,Nat.cast_add]
      linarith [Nat.cast_nonneg (α:=ℝ) ell]
    change fockEnergyWeight (a,r)*(pureLossWeight eta (a+ell) ell^2*fockDiagonal T.val (a+ell,r))≤
      pureLossWeight eta (a+ell) ell^2*(fockEnergyWeight (a+ell,r)*fockDiagonal T.val (a+ell,r))
    calc
      _ = pureLossWeight eta (a+ell) ell^2*(fockEnergyWeight (a,r)*fockDiagonal T.val (a+ell,r)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hw (fock_diagonal_nonneg hp _)) (sq_nonneg _)
  have hj := hu.of_nonneg_of_le hb hle
  have hout : HasSum (fun p=>fockEnergyWeight p*fockDiagonal (pureLoss eta h0 h1 T).val p)
      (∑' p,b p) :=
    hj.hasSum.prod_fiberwise (fun p=>(pure_loss_diagonal_sum eta h0 h1 T p).mul_left (fockEnergyWeight p))
  refine ⟨hout.summable,?_⟩
  rw [hout.tsum_eq]
  exact (hj.tsum_le_tsum hle hu).trans_eq (pure_loss_lift_sum h0 h1 f hf he)

/-- The literal output from the same source TMSV has finite energy even
when 0<eta<1 and the output has no pure-state representation. -/
theorem source_tmsv_loss_energy (n eta : ℝ) (hn : 0<n) (h0 : 0≤eta) (h1 : eta≤1) :
    HasFiniteFockEnergy (pureLossDensity eta h0 h1 (sourceTMSV n hn)).operator ∧
    (∑' p,fockEnergyWeight p*fockDiagonal
      (pureLossDensity eta h0 h1 (sourceTMSV n hn)).operator p)≤2*n+1 := by
  have h := pure_loss_energy_bound eta h0 h1 (ofDensity (sourceTMSV n hn))
    (sourceTMSV n hn).positive (source_tmsv_energy_sum n hn).summable
  refine ⟨h.1,?_⟩
  exact h.2.trans_eq (source_tmsv_energy_sum n hn).tsum_eq

theorem source_tmsv_loss_quadrature_images (n eta : ℝ) (hn : 0<n) (h0 : 0≤eta) (h1 : eta≤1) :
    ∃ F : (Fin 2 × Fin 2) → FockOperator (ℕ × ℕ),
      (∀ i,IsFockHilbertSchmidt (F i)) ∧
      (∀ i x,HasQuadratureImage i
        (CFC.sqrt (pureLossDensity eta h0 h1 (sourceTMSV n hn)).operator x) (F i x)) :=
  finite_energy_quadrature_images _ (pureLossDensity eta h0 h1 (sourceTMSV n hn)).positive
    (source_tmsv_loss_energy n eta hn h0 h1).1

end FockTraceClass
end Inflation.Bosonic

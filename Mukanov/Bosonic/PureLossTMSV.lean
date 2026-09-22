import Mukanov.Bosonic.PureLossChannel
import Mukanov.Bosonic.PartialTransposeDomain
import Mukanov.Bosonic.TraceJordan
import Mukanov.Bosonic.TMSVCutoff

/-! The actual infinite TMSV input is sent through the reduced pure-loss
map. Its actual trace-class PT has a finite-ket NPT witness for every eta>0,
including genuinely noisy 0<eta<1. No Gaussian spectral formula is assumed. -/
noncomputable section
namespace Mukanov.Bosonic
open Filter Topology InnerProductSpace
open scoped ComplexOrder ENNReal

namespace FockTraceClass

def schmidtInput (c : ℕ → ℝ) : FockTraceClass (ℕ × ℕ) :=
  rankOneOp (schmidtVector c) (schmidtVector c)

def schmidtPT (c : ℕ → ℝ) (hc : Summable c) (hn : ∀ k,0 ≤ c k) : FockTraceClass (ℕ × ℕ) :=
  ⟨schmidtPartialTranspose c,(schmidt_partial_transpose_trace_class c hc hn).1⟩

def tmsvLossInput (lam : ℝ) : FockTraceClass (ℕ × ℕ) := schmidtInput (tmsvCoefficient lam)

def tmsvLossInputPT (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam<1) : FockTraceClass (ℕ × ℕ) :=
  schmidtPT (tmsvCoefficient lam) (tmsv_coefficient_sum h0 h1).summable (tmsv_coefficient_nonneg h0)

/-- The full output state and its PT are applications of the same already
constructed trace-class channel, not outputs defined by desired coefficients. -/
def tmsvLossOutput (eta : ℝ) (he0 : 0 ≤ eta) (he1 : eta ≤ 1) (lam : ℝ) :
    FockTraceClass (ℕ × ℕ) := pureLoss eta he0 he1 (tmsvLossInput lam)

def tmsvLossOutputPT (eta : ℝ) (he0 : 0 ≤ eta) (he1 : eta ≤ 1)
    (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam<1) : FockTraceClass (ℕ × ℕ) :=
  pureLoss eta he0 he1 (tmsvLossInputPT lam h0 h1)

/-- Both output operators are in trace class by construction, and all
state/PT properties are derived from the original input and actual channel. -/
theorem tmsv_loss_output_domain {eta lam : ℝ} (he0 : 0 ≤ eta) (he1 : eta ≤ 1)
    (h0 : 0 ≤ lam) (h1 : lam<1) :
    0 ≤ (tmsvLossOutput eta he0 he1 lam).val ∧
    trace (tmsvLossOutput eta he0 he1 lam)=1 ∧
    HasReferencePartialTranspose (tmsvLossOutput eta he0 he1 lam).val
      (tmsvLossOutputPT eta he0 he1 lam h0 h1).val ∧
    IsSelfAdjoint (tmsvLossOutputPT eta he0 he1 lam h0 h1).val ∧
    trace (tmsvLossOutputPT eta he0 he1 lam h0 h1)=1 := by
  have hn := tmsv_state_normalized h0 h1
  have hp : 0 ≤ (tmsvLossOutput eta he0 he1 lam).val := pure_loss_nonneg eta he0 he1 _ hn.2.1
  have htr : trace (tmsvLossOutput eta he0 he1 lam)=1 :=
    (pure_loss_trace eta he0 he1 _).trans hn.2.2.1
  have hpt := pure_loss_partial_transpose he0 he1 (tmsvLossInput lam) (tmsvLossInputPT lam h0 h1)
    (tmsv_partial_transpose_trace_norm h0 h1).1
  refine ⟨hp,htr,hpt,reference_pt_selfadjoint hpt hp.isSelfAdjoint,?_⟩
  exact (reference_pt_trace hpt).trans htr

lemma schmidt_pt_coefficient (c : ℕ → ℝ) (hc : Summable c) (hn : ∀ k,0 ≤ c k)
    (a b r s : ℕ) :
    inner ℂ (ket (a,r)) ((schmidtPT c hc hn).val (ket (b,s)))=
      if a=s ∧ r=b then ((c b*c s : ℝ):ℂ) else 0 := by
  change inner ℂ (ket (a,r)) (schmidtPartialTranspose c (ket (b,s)))=_
  rw [schmidt_partial_transpose_ket c hc hn]
  simp only [inner_smul_right,ket_inner,ket_apply,Prod.mk.injEq]
  by_cases h : a=s ∧ r=b
  · simp [h.1,h.2]
  · have hh : ¬(s=a ∧ b=r) := by simpa only [eq_comm] using h
    simp [h,hh]

/-- Closed coefficient formula derived by summing the actual Kraus action.
Each coefficient has at most one lost-photon contribution for the input PT. -/
theorem pure_loss_schmidt_pt_coefficient {eta : ℝ} (he0 : 0 ≤ eta) (he1 : eta ≤ 1)
    (c : ℕ → ℝ) (hc : Summable c) (hn : ∀ k,0 ≤ c k) (a b r s : ℕ) :
    inner ℂ (ket (a,r)) ((pureLoss eta he0 he1 (schmidtPT c hc hn)).val (ket (b,s)))=
      if a ≤ s ∧ b+(s-a)=r then
        (pureLossWeight eta s (s-a):ℂ)*(pureLossWeight eta r (s-a):ℂ)*(c r*c s:ℝ) else 0 := by
  have hh := (pure_loss_coefficient eta he0 he1 (schmidtPT c hc hn) a b r s).tsum_eq.symm
  rw [hh]
  simp only [schmidt_pt_coefficient]
  rw [tsum_eq_single (s-a)]
  · by_cases h : a ≤ s ∧ b+(s-a)=r
    · have ha : a+(s-a)=s := Nat.add_sub_of_le h.1
      simp [ha,h.1,h.2]
    · have hh : ¬(a+(s-a)=s ∧ r=b+(s-a)) := by omega
      simp [h,hh]
  · intro ell hell
    have h : ¬(a+ell=s ∧ r=b+ell) := by omega
    simp only [h,ite_false,mul_zero]

/-- Literal compression of the ACTUAL output PT onto |0,1>,|1,0>. -/
theorem tmsv_loss_pt_two_ket_block {eta lam : ℝ} (he0 : 0 ≤ eta) (he1 : eta ≤ 1)
    (h0 : 0 ≤ lam) (h1 : lam<1) :
    let S := (tmsvLossOutputPT eta he0 he1 lam h0 h1).val
    inner ℂ (ket (0,1)) (S (ket (0,1)))=((1-lam^2)*lam^2*(1-eta):ℝ) ∧
    inner ℂ (ket (0,1)) (S (ket (1,0)))=((1-lam^2)*lam*Real.sqrt eta:ℝ) ∧
    inner ℂ (ket (1,0)) (S (ket (0,1)))=((1-lam^2)*lam*Real.sqrt eta:ℝ) ∧
    inner ℂ (ket (1,0)) (S (ket (1,0)))=0 := by
  have hc := (tmsv_coefficient_sum h0 h1).summable
  have hn := tmsv_coefficient_nonneg h0
  have hs : (Real.sqrt (1-lam^2))^2=1-lam^2 := Real.sq_sqrt (by nlinarith)
  have he : (Real.sqrt (1-eta))^2=1-eta := Real.sq_sqrt (by linarith)
  dsimp only [tmsvLossOutputPT,tmsvLossInputPT]
  simp only [pure_loss_schmidt_pt_coefficient he0 he1 _ hc hn]
  norm_num [pureLossWeight,tmsvCoefficient]
  push_cast
  constructor
  · norm_cast
    calc
      _ = (Real.sqrt (1-lam^2))^2*lam^2*(Real.sqrt (1-eta))^2 := by ring
      _ = _ := by rw [hs,he]
  · constructor <;> norm_cast
    · calc
        _ = (Real.sqrt (1-lam^2))^2*lam*Real.sqrt eta := by ring
        _ = _ := by rw [hs]
    · calc
        _ = (Real.sqrt (1-lam^2))^2*lam*Real.sqrt eta := by ring
        _ = _ := by rw [hs]

/-- The witness has finite support and belongs to the actual infinite
Hilbert space. No eigenvalue or Williamson formula is used. -/
def pureLossNPTVector (eta lam : ℝ) : FockSpace (ℕ × ℕ) :=
  (Real.sqrt eta:ℂ) • ket (0,1)-(lam:ℂ) • ket (1,0)

theorem tmsv_loss_npt_expectation {eta lam : ℝ} (he0 : 0 ≤ eta) (he1 : eta ≤ 1)
    (h0 : 0 ≤ lam) (h1 : lam<1) :
    (inner ℂ (pureLossNPTVector eta lam)
      ((tmsvLossOutputPT eta he0 he1 lam h0 h1).val (pureLossNPTVector eta lam))).re=
      -(1-lam^2)*eta*lam^2*(1+eta) := by
  obtain ⟨h00,h01,h10,h11⟩ := tmsv_loss_pt_two_ket_block he0 he1 h0 h1
  dsimp only [pureLossNPTVector]
  simp only [map_sub,map_smul,inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,h00,h01,h10,h11,mul_zero,sub_zero]
  norm_cast
  have he := Real.sq_sqrt he0
  ring_nf
  rw [he]
  ring

/-- NPT and strictly positive actual logarithmic negativity at EVERY
nonzero transmission, including 0<eta<1, with the trace-class domain proved. -/
theorem tmsv_loss_npt_log_positive {eta lam : ℝ} (he0 : 0<eta) (he1 : eta ≤ 1)
    (h0 : 0<lam) (h1 : lam<1) :
    ¬0 ≤ (tmsvLossOutputPT eta he0.le he1 lam h0.le h1).val ∧
    0<Real.log (‖tmsvLossOutputPT eta he0.le he1 lam h0.le h1‖) := by
  have hdom := tmsv_loss_output_domain he0.le he1 h0.le h1
  have hn : ¬0 ≤ (tmsvLossOutputPT eta he0.le he1 lam h0.le h1).val := by
    intro hpos
    have ht := ((ContinuousLinearMap.nonneg_iff_isPositive _).mp hpos).re_inner_nonneg_right
      (pureLossNPTVector eta lam)
    change 0 ≤ (inner ℂ (pureLossNPTVector eta lam)
      ((tmsvLossOutputPT eta he0.le he1 lam h0.le h1).val (pureLossNPTVector eta lam))).re at ht
    rw [tmsv_loss_npt_expectation he0.le he1 h0.le h1] at ht
    have hs : 0<1-lam^2 := by nlinarith
    have hp : 0<(1-lam^2)*eta*lam^2*(1+eta) := by positivity
    linarith
  refine ⟨hn,?_⟩
  exact (selfadjoint_trace_one_log_norm _ hdom.2.2.2.1
    (tmsvLossOutputPT eta he0.le he1 lam h0.le h1).property hdom.2.2.2.2).2.2.mpr hn

end FockTraceClass
end Mukanov.Bosonic

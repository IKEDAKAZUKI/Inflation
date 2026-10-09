import Inflation.Bosonic.PureLossIsometry
import Inflation.Bosonic.PartialTrace

/-! Vacuum pure loss as a genuine trace-class map on the system and ANY
reference. Kraus terms are extracted from the binomial isometry; no output
covariance or channel-existence certificate is an input. -/
noncomputable section
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace
open scoped ComplexOrder ENNReal

def pureLossKraus {κ : Type*} (eta : ℝ) (h0 : 0 ≤ eta) (h1 : eta ≤ 1) (ell : ℕ) :
    FockOperator (ℕ × κ) :=
  (fockSlice ell).comp (pureLossIsometry (κ:=κ) eta h0 h1).toContinuousLinearMap

@[simp] theorem pure_loss_kraus_apply {κ : Type*} (eta : ℝ) (h0 : 0 ≤ eta) (h1 : eta ≤ 1)
    (ell : ℕ) (x : FockSpace (ℕ × κ)) (a : ℕ) (r : κ) :
    pureLossKraus eta h0 h1 ell x (a,r)=
      (pureLossWeight eta (a+ell) ell : ℂ)*x (a+ell,r) := rfl

lemma pure_loss_kraus_adjoint_ket {κ : Type*} (eta : ℝ) (h0 : 0 ≤ eta) (h1 : eta ≤ 1)
    (ell a : ℕ) (r : κ) :
    (pureLossKraus eta h0 h1 ell).adjoint (ket (a,r))=
      (pureLossWeight eta (a+ell) ell : ℂ) • ket (a+ell,r) := by
  apply ext_inner_right ℂ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_left,ket_inner,inner_smul_left,ket_inner]
  simp only [pure_loss_kraus_apply,Complex.conj_ofReal]

/-- Strong normalization of the Kraus family at every Hilbert vector. -/
theorem pure_loss_kraus_square_sum {κ : Type*} (eta : ℝ) (h0 : 0 ≤ eta) (h1 : eta ≤ 1)
    (x : FockSpace (ℕ × κ)) :
    HasSum (fun ell : ℕ=>‖pureLossKraus eta h0 h1 ell x‖^2) (‖x‖^2) := by
  have h := fock_slice_square_sum (pureLossIsometry eta h0 h1 x)
  simpa only [LinearIsometry.norm_map,pureLossKraus,ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap] using h

namespace FockTraceClass

def pureLoss {κ : Type*} (eta : ℝ) (h0 : 0 ≤ eta) (h1 : eta ≤ 1) :
    FockTraceClass (ℕ × κ) →L[ℂ] FockTraceClass (ℕ × κ) :=
  partialTrace.comp (isometryPush (pureLossIsometry eta h0 h1))

lemma pure_loss_trace {κ : Type*} (eta : ℝ) (h0 : 0 ≤ eta) (h1 : eta ≤ 1)
    (T : FockTraceClass (ℕ × κ)) : trace (pureLoss eta h0 h1 T)=trace T := by
  simp only [pureLoss,ContinuousLinearMap.comp_apply,partial_trace_trace,isometryPush_trace]

lemma pure_loss_nonneg {κ : Type*} (eta : ℝ) (h0 : 0 ≤ eta) (h1 : eta ≤ 1)
    (T : FockTraceClass (ℕ × κ)) (hT : 0 ≤ T.val) : 0 ≤ (pureLoss eta h0 h1 T).val :=
  partial_trace_nonneg _ (sandwich_nonneg _ _ hT)

lemma pure_loss_norm_le {κ : Type*} (eta : ℝ) (h0 : 0 ≤ eta) (h1 : eta ≤ 1)
    (T : FockTraceClass (ℕ × κ)) : ‖pureLoss eta h0 h1 T‖ ≤ ‖T‖ := by
  let V := (pureLossIsometry (κ:=κ) eta h0 h1).toContinuousLinearMap
  have hV : ‖V‖ ≤ 1 := by
    apply V.opNorm_le_bound (by norm_num)
    intro x
    change ‖pureLossIsometry eta h0 h1 x‖ ≤ 1*‖x‖
    simp only [LinearIsometry.norm_map,one_mul,le_refl]
  have hpush := sandwich_norm_le V V.adjoint T
  rw [ContinuousLinearMap.adjoint.norm_map] at hpush
  have hbound : ‖isometryPush (pureLossIsometry eta h0 h1) T‖ ≤ ‖T‖ := by
    apply hpush.trans
    calc
      _ ≤ 1*‖T‖*1 := by gcongr
      _ = _ := by ring
  exact (partial_trace_norm_le _).trans hbound

/-- A full trace-norm Kraus series, not an operator-norm completeness claim. -/
theorem pure_loss_hasSum {κ : Type*} (eta : ℝ) (h0 : 0 ≤ eta) (h1 : eta ≤ 1)
    (T : FockTraceClass (ℕ × κ)) :
    HasSum (fun ell : ℕ=>sandwich (pureLossKraus eta h0 h1 ell)
      (pureLossKraus eta h0 h1 ell).adjoint T) (pureLoss eta h0 h1 T) := by
  have h := partial_trace_hasSum (isometryPush (pureLossIsometry eta h0 h1) T)
  have he : ∀ ell : ℕ,partialTraceTerm ell (isometryPush (pureLossIsometry eta h0 h1) T)=
      sandwich (pureLossKraus eta h0 h1 ell) (pureLossKraus eta h0 h1 ell).adjoint T := by
    intro ell
    apply Subtype.ext
    simp only [partialTraceTerm,isometryPush,sandwich_val,pureLossKraus,ContinuousLinearMap.adjoint_comp]
    rfl
  simpa only [he,pureLoss,ContinuousLinearMap.comp_apply] using h

lemma pure_loss_term_coefficient {κ : Type*} (eta : ℝ) (h0 : 0 ≤ eta) (h1 : eta ≤ 1)
    (T : FockTraceClass (ℕ × κ)) (ell a b : ℕ) (r s : κ) :
    inner ℂ (ket (a,r))
      ((sandwich (pureLossKraus eta h0 h1 ell) (pureLossKraus eta h0 h1 ell).adjoint T).val (ket (b,s)))=
    (pureLossWeight eta (a+ell) ell : ℂ)*(pureLossWeight eta (b+ell) ell : ℂ)*
      inner ℂ (ket (a+ell,r)) (T.val (ket (b+ell,s))) := by
  rw [sandwich_val]
  simp only [ContinuousLinearMap.comp_apply]
  rw [← ContinuousLinearMap.adjoint_inner_left,pure_loss_kraus_adjoint_ket,pure_loss_kraus_adjoint_ket,
    map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal]
  ring

/-- Coefficients are derived from the actual channel, including all high
photon contributions. These are not a definition of a finite output block. -/
theorem pure_loss_coefficient {κ : Type*} (eta : ℝ) (h0 : 0 ≤ eta) (h1 : eta ≤ 1)
    (T : FockTraceClass (ℕ × κ)) (a b : ℕ) (r s : κ) :
    HasSum (fun ell : ℕ=>(pureLossWeight eta (a+ell) ell : ℂ)*(pureLossWeight eta (b+ell) ell : ℂ)*
      inner ℂ (ket (a+ell,r)) (T.val (ket (b+ell,s))))
      (inner ℂ (ket (a,r)) ((pureLoss eta h0 h1 T).val (ket (b,s)))) := by
  have h := ((innerSL ℂ (ket (a,r))).comp
    ((ContinuousLinearMap.apply ℂ (FockSpace (ℕ × κ)) (ket (b,s))).comp toOperator)).hasSum
      (pure_loss_hasSum eta h0 h1 T)
  change HasSum (fun ell=>inner ℂ (ket (a,r))
    ((sandwich (pureLossKraus eta h0 h1 ell) (pureLossKraus eta h0 h1 ell).adjoint T).val (ket (b,s))))
    (inner ℂ (ket (a,r)) ((pureLoss eta h0 h1 T).val (ket (b,s)))) at h
  simpa only [pure_loss_term_coefficient] using h

/-- Reference transposition commutes ON ITS PROVED DOMAIN with this actual
local channel. Both resulting operators are in the same Banach trace class. -/
theorem pure_loss_partial_transpose {eta : ℝ} (h0 : 0 ≤ eta) (h1 : eta ≤ 1)
    (T S : FockTraceClass (ℕ × ℕ)) (hTS : HasReferencePartialTranspose T.val S.val) :
    HasReferencePartialTranspose (pureLoss eta h0 h1 T).val (pureLoss eta h0 h1 S).val := by
  intro a b r s
  have hS := pure_loss_coefficient eta h0 h1 S a b r s
  have hT := pure_loss_coefficient eta h0 h1 T a b s r
  have he : ∀ ell : ℕ,inner ℂ (ket (a+ell,r)) (S.val (ket (b+ell,s)))=
      inner ℂ (ket (a+ell,s)) (T.val (ket (b+ell,r))) := fun ell=>hTS (a+ell) (b+ell) r s
  simp only [he] at hS
  exact hS.unique hT

/-- The two trace-norm cutoffs are propagated independently. -/
theorem pure_loss_two_distances {κ : Type*} (eta : ℝ) (h0 : 0 ≤ eta) (h1 : eta ≤ 1)
    (T Tk S Sk : FockTraceClass (ℕ × κ)) :
    ‖pureLoss eta h0 h1 T-pureLoss eta h0 h1 Tk‖ ≤ ‖T-Tk‖ ∧
    ‖pureLoss eta h0 h1 S-pureLoss eta h0 h1 Sk‖ ≤ ‖S-Sk‖ := by
  simpa only [← map_sub] using ⟨pure_loss_norm_le eta h0 h1 (T-Tk),pure_loss_norm_le eta h0 h1 (S-Sk)⟩

end FockTraceClass

def pureLossDensity {κ : Type*} (eta : ℝ) (h0 : 0 ≤ eta) (h1 : eta ≤ 1)
    (rho : FockDensity (ℕ × κ)) : FockDensity (ℕ × κ) where
  operator:=(FockTraceClass.pureLoss eta h0 h1 (FockTraceClass.ofDensity rho)).val
  traceClass:=(FockTraceClass.pureLoss eta h0 h1 (FockTraceClass.ofDensity rho)).property
  positive:=FockTraceClass.pure_loss_nonneg eta h0 h1 _ rho.positive
  trace_one:=(FockTraceClass.pure_loss_trace eta h0 h1 (FockTraceClass.ofDensity rho)).trans rho.trace_one

end Inflation.Bosonic

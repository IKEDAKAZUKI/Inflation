import Inflation.Bosonic.LocalChannels
import Inflation.Bosonic.PureLossEB

/-! The concrete noisy loss family realizes the operator channel interface.
The local map is extracted by an actual unit-reference isometry. Tensor
compatibility is proved by the convergent Kraus coefficients for every
trace-class input, not inserted as an existence or Gaussian-matrix field. -/
noncomputable section
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace
open scoped ComplexOrder ENNReal

/-- Removing a one-dimensional reference is a Hilbert isometry. -/
def unitReferenceDrop (ι : Type*) : FockSpace (ι × Unit) →ₗᵢ[ℂ] FockSpace ι where
  toLinearMap := (fockSlice ()).toLinearMap
  norm_map' := by
    intro x
    change ‖fockSlice () x‖=‖x‖
    have h : ‖fockSlice () x‖^2=‖x‖^2 := by
      simpa [tsum_fintype] using (fock_slice_square_sum x).tsum_eq
    nlinarith [norm_nonneg (fockSlice () x),norm_nonneg x]

@[simp] lemma unit_reference_drop_adjoint_ket {ι : Type*} (i : ι) :
    (unitReferenceDrop ι).toContinuousLinearMap.adjoint (ket i)=ket (i,()) :=
  fock_slice_adjoint_ket () i

namespace FockTraceClass

lemma unit_drop_push_coefficient {ι : Type*} (T : FockTraceClass (ι × Unit)) (a b : ι) :
    inner ℂ (ket a) ((isometryPush (unitReferenceDrop ι) T).val (ket b))=
      inner ℂ (ket (a,())) (T.val (ket (b,()))) := by
  change inner ℂ (ket a) ((unitReferenceDrop ι).toContinuousLinearMap
    (T.val ((unitReferenceDrop ι).toContinuousLinearMap.adjoint (ket b))))=_
  rw [← ContinuousLinearMap.adjoint_inner_left,unit_reference_drop_adjoint_ket,
    unit_reference_drop_adjoint_ket]

/-- The local single-mode Schrödinger map is an actual trace-class map. -/
def pureLossLocal (eta : ℝ) (he0 : 0≤eta) (he1 : eta≤1) : FockTraceClass ℕ →L[ℂ] FockTraceClass ℕ :=
  (isometryPush (unitReferenceDrop ℕ)).comp
    ((pureLoss eta he0 he1 (κ:=Unit)).comp (rightProduct (ket ())))

lemma pure_loss_local_positive (eta : ℝ) (he0 : 0≤eta) (he1 : eta≤1)
    (T : FockTraceClass ℕ) (hT : 0≤T.val) : 0≤(pureLossLocal eta he0 he1 T).val := by
  exact sandwich_nonneg (unitReferenceDrop ℕ).toContinuousLinearMap _
    (pure_loss_nonneg eta he0 he1 _ (sandwich_nonneg (fockRightEmbed (ket ())) T hT))

lemma pure_loss_local_trace (eta : ℝ) (he0 : 0≤eta) (he1 : eta≤1)
    (T : FockTraceClass ℕ) : trace (pureLossLocal eta he0 he1 T)=trace T := by
  simp only [pureLossLocal,ContinuousLinearMap.comp_apply,isometryPush_trace,pure_loss_trace]
  exact right_product_trace (ket ()) (ket_norm ()) T

lemma pure_loss_local_coefficient (eta : ℝ) (he0 : 0≤eta) (he1 : eta≤1)
    (T : FockTraceClass ℕ) (a b : ℕ) :
    HasSum (fun ell : ℕ=>(pureLossWeight eta (a+ell) ell : ℂ)*(pureLossWeight eta (b+ell) ell : ℂ)*
      inner ℂ (ket (a+ell)) (T.val (ket (b+ell))))
      (inner ℂ (ket a) ((pureLossLocal eta he0 he1 T).val (ket b))) := by
  have h := pure_loss_coefficient eta he0 he1 (rightProduct (ket ()) T) a b () ()
  change HasSum _ (inner ℂ (ket a) ((isometryPush (unitReferenceDrop ℕ)
    (pureLoss eta he0 he1 (rightProduct (ket ()) T))).val (ket b)))
  rw [unit_drop_push_coefficient]
  simpa only [right_product_coefficient,ket_apply,ite_true,star_one,mul_one,one_mul] using h

/-- The actual reference extension acts on products by the actual local map.
Both sides are trace-class operators; coefficient sums are justified by the
previously constructed Kraus channel, including all nonpositive inputs. -/
theorem pure_loss_product_compatibility {κ : Type*} (eta : ℝ) (he0 : 0≤eta) (he1 : eta≤1)
    (y : FockSpace κ) (T : FockTraceClass ℕ) :
    pureLoss eta he0 he1 (rightProduct y T)=rightProduct y (pureLossLocal eta he0 he1 T) := by
  apply FockTraceClass.ext
  apply operator_ext_ket
  rintro ⟨b,s⟩
  apply lp.ext
  funext p
  rcases p with ⟨a,r⟩
  have hcoef : inner ℂ (ket (a,r)) ((pureLoss eta he0 he1 (rightProduct y T)).val (ket (b,s)))=
    inner ℂ (ket (a,r)) ((rightProduct y (pureLossLocal eta he0 he1 T)).val (ket (b,s))) := by
    rw [right_product_coefficient]
    have hL := pure_loss_coefficient eta he0 he1 (rightProduct y T) a b r s
    have hR := (pure_loss_local_coefficient eta he0 he1 T a b).mul_left (star (y s)*y r)
    apply HasSum.unique _ hR
    apply hL.congr_fun
    intro ell
    rw [right_product_coefficient]
    ring
  simpa only [ket_inner] using hcoef

end FockTraceClass

/-- A concrete nonunitary realization, not merely an abstract channel record. -/
def pureLossFockChannel (eta : ℝ) (he0 : 0≤eta) (he1 : eta≤1) : FockChannel ℕ ℕ where
  map := FockTraceClass.pureLossLocal eta he0 he1
  positive := FockTraceClass.pure_loss_local_positive eta he0 he1
  trace_preserving := FockTraceClass.pure_loss_local_trace eta he0 he1
  tensor := fun _κ=>FockTraceClass.pureLoss eta he0 he1
  tensor_positive := fun _κ=>FockTraceClass.pure_loss_nonneg eta he0 he1
  tensor_trace := fun _κ=>FockTraceClass.pure_loss_trace eta he0 he1
  tensor_product := fun _κ=>FockTraceClass.pure_loss_product_compatibility eta he0 he1

/-- The actual channel record satisfies the full all-reference EB criterion. -/
theorem pureLossFockChannel_eb_iff (eta : ℝ) (he0 : 0≤eta) (he1 : eta≤1) :
    (pureLossFockChannel eta he0 he1).IsEntanglementBreaking ↔ eta=0 :=
  FockTraceClass.pure_loss_all_reference_eb_iff eta he0 he1

/-- A reset followed later by any positive-transmission loss channel is a
concrete EB revival, and cannot have an intervening local CPTP factorization. -/
theorem pure_loss_reset_revival_no_factorization (eta : ℝ) (he0 : 0<eta) (he1 : eta≤1) :
    ¬∃ D : FockChannel ℕ ℕ,
      pureLossFockChannel eta he0.le he1=D.comp (pureLossFockChannel 0 (by norm_num) (by norm_num)) := by
  rintro ⟨D,hD⟩
  have hzero := (pureLossFockChannel_eb_iff 0 (by norm_num) (by norm_num)).mpr rfl
  have he := FockChannel.eb_postprocessing D _ hzero
  rw [← hD] at he
  exact he0.ne' ((pureLossFockChannel_eb_iff eta he0.le he1).mp he)

end Inflation.Bosonic

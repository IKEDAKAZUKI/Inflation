import Inflation.Bosonic.PreparedDilation
import Inflation.Bosonic.PurificationCovariance

/-! Actual rectangular Hilbert--Schmidt factors built from square-summable
columns. The factor is identified with an existing trace-norm series. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace
open scoped ComplexOrder ENNReal
open FockTraceClass

/-- The adjoint of the row construction has exactly the specified columns. -/
def fockColumnOperator {ι κ : Type*} (v : κ → FockSpace ι)
    (hv : Summable (fun k => ‖v k‖^2)) : FockSpace κ →L[ℂ] FockSpace ι :=
  (fockRowOperator v hv).adjoint

@[simp] theorem fock_column_operator_ket {ι κ : Type*} (v : κ → FockSpace ι)
    (hv : Summable (fun k => ‖v k‖^2)) (k : κ) :
    fockColumnOperator v hv (ket k) = v k :=
  fock_row_operator_adjoint_ket v hv k

@[simp] theorem fock_column_adjoint_apply {ι κ : Type*} (v : κ → FockSpace ι)
    (hv : Summable (fun k => ‖v k‖^2)) (x : FockSpace ι) (k : κ) :
    (fockColumnOperator v hv).adjoint x k = inner ℂ (v k) x := by
  simp only [fockColumnOperator, ContinuousLinearMap.adjoint_adjoint,
    fock_row_operator_apply]

theorem fock_column_operator_hs {ι κ : Type*} (v : κ → FockSpace ι)
    (hv : Summable (fun k => ‖v k‖^2)) :
    IsFockHilbertSchmidt (fockColumnOperator v hv) := by
  simpa only [IsFockHilbertSchmidt, fock_column_operator_ket] using hv

/-- The same trace-class limit is the constructed factor times its adjoint. -/
theorem column_factorization_of_hasSum {ι κ : Type*}
    (rho : FockTraceClass ι) (v : κ → FockSpace ι)
    (hv : Summable (fun k => ‖v k‖^2))
    (hseries : HasSum (fun k => rankOneOp (v k) (v k)) rho) :
    rho.val = (fockColumnOperator v hv).comp (fockColumnOperator v hv).adjoint := by
  let T := fockColumnOperator v hv
  apply ContinuousLinearMap.ext
  intro x
  have hl := ((ContinuousLinearMap.apply ℂ (FockSpace ι) x).comp toOperator).hasSum hseries
  have hb : HasSum (fun k => (T.adjoint x k) • ket k) (T.adjoint x) :=
    (fockBasis κ).hasSum_repr (T.adjoint x)
  have hr := T.hasSum hb
  apply hl.unique
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    toOperator_apply, rankOneOp_val, rankOne_apply, map_smul,
    T, fock_column_operator_ket, fock_column_adjoint_apply] using hr

/-- Raw moments of a column factor retain the full complex Gram series. -/
theorem fock_column_inner {ι κ : Type*} (v w : κ → FockSpace ι)
    (hv : Summable (fun k => ‖v k‖^2)) (hw : Summable (fun k => ‖w k‖^2)) :
    fockHSInner (fockColumnOperator v hv) (fockColumnOperator w hw) =
      ∑' k, inner ℂ (v k) (w k) := by
  simp only [fockHSInner, fock_column_operator_ket]

end Inflation.Bosonic

import Inflation.Bosonic.TraceMaps

/-! Coordinate slices of the actual Hilbert tensor product l2(I x E).
The environment sum is a Hilbert sum, not operator-norm Kraus convergence. -/
set_option maxHeartbeats 800000
noncomputable section
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace
open scoped ComplexOrder ENNReal

lemma fock_coordinate_square_sum {ι : Type*} (x : FockSpace ι) :
    HasSum (fun i=>‖x i‖^2) (‖x‖^2) := by
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
    lp.hasSum_norm (by norm_num : 0<(2:ℝ≥0∞).toReal) x

lemma fock_slice_summable {ι κ : Type*} (e : κ) (x : FockSpace (ι × κ)) :
    Summable (fun i=>‖x (i,e)‖^2) := by
  exact (fock_coordinate_square_sum x).summable.comp_injective
    (fun i j hij=>congrArg Prod.fst hij)

def fockSliceVector {ι κ : Type*} (e : κ) (x : FockSpace (ι × κ)) : FockSpace ι :=
  ⟨fun i=>x (i,e),memℓp_gen (by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using fock_slice_summable e x)⟩

lemma fock_slice_norm_le {ι κ : Type*} (e : κ) (x : FockSpace (ι × κ)) :
    ‖fockSliceVector e x‖ ≤ ‖x‖ := by
  have h := tsum_comp_le_tsum_of_inj (fock_coordinate_square_sum x).summable
    (fun p=>sq_nonneg ‖x p‖) (fun i j hij=>congrArg Prod.fst hij :
      Function.Injective (fun i : ι=>(i,e)))
  change (∑' i,‖fockSliceVector e x i‖^2) ≤ ∑' p,‖x p‖^2 at h
  rw [(fock_coordinate_square_sum _).tsum_eq,(fock_coordinate_square_sum _).tsum_eq] at h
  nlinarith [norm_nonneg (fockSliceVector e x),norm_nonneg x]

/-- Environment-basis extraction as an actual contraction. -/
def fockSlice {ι κ : Type*} (e : κ) : FockSpace (ι × κ) →L[ℂ] FockSpace ι :=
  ({toFun:=fockSliceVector e,
    map_add':=by intro x y;apply lp.ext;funext i;rfl,
    map_smul':=by intro z x;apply lp.ext;funext i;rfl} :
    FockSpace (ι × κ) →ₗ[ℂ] FockSpace ι).mkContinuous 1 (by
      intro x
      change ‖fockSliceVector e x‖ ≤ 1*‖x‖
      simpa only [one_mul] using fock_slice_norm_le e x)

@[simp] theorem fock_slice_apply {ι κ : Type*} (e : κ) (x : FockSpace (ι × κ)) (i : ι) :
    fockSlice e x i=x (i,e) := rfl

lemma fock_slice_opNorm {ι κ : Type*} (e : κ) : ‖fockSlice (ι:=ι) e‖ ≤ 1 := by
  apply (fockSlice (ι:=ι) e).opNorm_le_bound (by norm_num)
  intro x
  change ‖fockSliceVector e x‖ ≤ 1*‖x‖
  simpa only [one_mul] using fock_slice_norm_le e x

@[simp] theorem fock_slice_adjoint_ket {ι κ : Type*} (e : κ) (i : ι) :
    (fockSlice e).adjoint (ket i)=ket (i,e) := by
  apply ext_inner_left ℂ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_right,inner_ket,inner_ket,fock_slice_apply]

/-- Pythagoras across all environment slices, including infinite references. -/
theorem fock_slice_square_sum {ι κ : Type*} (x : FockSpace (ι × κ)) :
    HasSum (fun e : κ=>‖fockSlice e x‖^2) (‖x‖^2) := by
  have h : HasSum (fun p : κ × ι=>‖x (p.2,p.1)‖^2) (‖x‖^2) :=
    (Equiv.prodComm κ ι).hasSum_iff.mpr (fock_coordinate_square_sum x)
  exact h.prod_fiberwise (fun e=>fock_coordinate_square_sum (fockSlice e x))

/-- Parseval for partial inner products; summability precedes rearrangement. -/
theorem fock_slice_inner_sum {ι κ : Type*} (x y : FockSpace (ι × κ)) :
    HasSum (fun e : κ=>inner ℂ (fockSlice e x) (fockSlice e y)) (inner ℂ x y) := by
  have h0 : HasSum (fun p : ι × κ=>inner ℂ (x p) (y p)) (inner ℂ x y) :=
    (lp.summable_inner x y).hasSum
  have h : HasSum (fun p : κ × ι=>inner ℂ (x (p.2,p.1)) (y (p.2,p.1))) (inner ℂ x y) :=
    (Equiv.prodComm κ ι).hasSum_iff.mpr h0
  exact h.prod_fiberwise (fun e=>(lp.summable_inner (fockSlice e x) (fockSlice e y)).hasSum)

/-- The HS columns of a right composition are literal joint basis columns. -/
lemma hs_slice_adjoint {ι κ ν : Type*}
    (P : FockSpace (ι × κ) →L[ℂ] FockSpace ν) (hP : IsFockHilbertSchmidt P) (e : κ) :
    IsFockHilbertSchmidt (P.comp (fockSlice e).adjoint) :=
  (hs_right_ideal P (fockSlice e).adjoint hP).1

theorem hs_slice_square_sum {ι κ ν : Type*}
    (P : FockSpace (ι × κ) →L[ℂ] FockSpace ν) (hP : IsFockHilbertSchmidt P) :
    HasSum (fun e : κ=>fockHSNorm (P.comp (fockSlice e).adjoint)^2) (fockHSNorm P^2) := by
  have h0 : HasSum (fun p : ι × κ=>‖P (ket p)‖^2) (fockHSNorm P^2) := by
    simpa only [hs_norm_sq,fockHSSquare] using hP.hasSum
  have h : HasSum (fun p : κ × ι=>‖P (ket (p.2,p.1))‖^2) (fockHSNorm P^2) :=
    (Equiv.prodComm κ ι).hasSum_iff.mpr h0
  apply h.prod_fiberwise
  intro e
  simpa only [hs_norm_sq,fockHSSquare,ContinuousLinearMap.comp_apply,fock_slice_adjoint_ket] using
    (hs_slice_adjoint P hP e).hasSum

end Inflation.Bosonic

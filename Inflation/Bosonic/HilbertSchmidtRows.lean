import Inflation.Bosonic.MixedCovariance
import Inflation.Bosonic.FockSlices

/-! Square-summable Hilbert rows construct actual bounded Hilbert--Schmidt
maps. This is used to compose unbounded sparse quadratures with density
square roots without declaring the quadratures themselves bounded. -/
noncomputable section
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace
open scoped ComplexOrder ENNReal

lemma row_inner_square_summable {ι κ : Type*} (r : ι → FockSpace κ)
    (hr : Summable (fun i=>‖r i‖^2)) (x : FockSpace κ) :
    Summable (fun i=>‖inner ℂ (r i) x‖^2) := by
  apply (hr.mul_right (‖x‖^2)).of_nonneg_of_le (fun _=>sq_nonneg _)
  intro i
  calc
    _ ≤ (‖r i‖*‖x‖)^2 := by gcongr; exact norm_inner_le_norm _ _
    _ = _ := mul_pow _ _ _

def fockRowVector {ι κ : Type*} (r : ι → FockSpace κ)
    (hr : Summable (fun i=>‖r i‖^2)) (x : FockSpace κ) : FockSpace ι :=
  ⟨fun i=>inner ℂ (r i) x,memℓp_gen (by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using row_inner_square_summable r hr x)⟩

lemma fock_row_vector_bound {ι κ : Type*} (r : ι → FockSpace κ)
    (hr : Summable (fun i=>‖r i‖^2)) (x : FockSpace κ) :
    ‖fockRowVector r hr x‖ ≤ Real.sqrt (∑' i,‖r i‖^2)*‖x‖ := by
  have hb : ∀ i,‖inner ℂ (r i) x‖^2≤‖r i‖^2*‖x‖^2 := by
    intro i
    calc
      _ ≤ (‖r i‖*‖x‖)^2 := by gcongr; exact norm_inner_le_norm _ _
      _ = _ := mul_pow _ _ _
  have hs := (row_inner_square_summable r hr x).tsum_le_tsum hb (hr.mul_right (‖x‖^2))
  rw [hr.tsum_mul_right] at hs
  have hn := (fock_coordinate_square_sum (fockRowVector r hr x)).tsum_eq
  change (∑' i,‖inner ℂ (r i) x‖^2)=‖fockRowVector r hr x‖^2 at hn
  rw [hn] at hs
  have hnonneg : 0≤∑' i,‖r i‖^2 := tsum_nonneg (fun i=>sq_nonneg ‖r i‖)
  have hsqrt := Real.sq_sqrt hnonneg
  rw [← hsqrt,← mul_pow] at hs
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x))).mp hs

/-- The continuous operator is CONSTRUCTED from its square-summable rows. -/
def fockRowOperator {ι κ : Type*} (r : ι → FockSpace κ)
    (hr : Summable (fun i=>‖r i‖^2)) : FockSpace κ →L[ℂ] FockSpace ι :=
  ({toFun:=fockRowVector r hr,
    map_add':=by intro x y;apply lp.ext;funext i;exact inner_add_right _ _ _,
    map_smul':=by intro z x;apply lp.ext;funext i;exact inner_smul_right _ _ _} :
    FockSpace κ →ₗ[ℂ] FockSpace ι).mkContinuous (Real.sqrt (∑' i,‖r i‖^2))
      (fock_row_vector_bound r hr)

@[simp] theorem fock_row_operator_apply {ι κ : Type*} (r : ι → FockSpace κ)
    (hr : Summable (fun i=>‖r i‖^2)) (x : FockSpace κ) (i : ι) :
    fockRowOperator r hr x i=inner ℂ (r i) x := rfl

@[simp] theorem fock_row_operator_adjoint_ket {ι κ : Type*} (r : ι → FockSpace κ)
    (hr : Summable (fun i=>‖r i‖^2)) (i : ι) :
    (fockRowOperator r hr).adjoint (ket i)=r i := by
  apply ext_inner_right ℂ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_left,ket_inner,fock_row_operator_apply]

/-- Both the Hilbert--Schmidt domain and the exact row norm are derived. -/
theorem fock_row_operator_hs {ι κ : Type*} (r : ι → FockSpace κ)
    (hr : Summable (fun i=>‖r i‖^2)) :
    IsFockHilbertSchmidt (fockRowOperator r hr) ∧
    fockHSNorm (fockRowOperator r hr)^2=∑' i,‖r i‖^2 := by
  have ha : IsFockHilbertSchmidt (fockRowOperator r hr).adjoint := by
    simpa only [IsFockHilbertSchmidt,fock_row_operator_adjoint_ket] using hr
  have h := hs_adjoint _ ha
  simp only [ContinuousLinearMap.adjoint_adjoint] at h
  refine ⟨h.1,?_⟩
  rw [h.2,hs_norm_sq]
  simp only [fockHSSquare,fock_row_operator_adjoint_ket]

end Inflation.Bosonic

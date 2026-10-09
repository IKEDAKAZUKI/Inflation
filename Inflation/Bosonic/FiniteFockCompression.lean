import Inflation.Bosonic.TraceMatrixUnits
import Mathlib.Analysis.Normed.Group.Tannery

/-! Finite number-basis compressions converge separately in the original
trace norm for every complex trace-class operator. This supplies two-sided
cutoff limits without assuming a bounded partial-transpose map. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace FockTraceClass
open scoped ENNReal

variable {ι : Type*} [DecidableEq ι]

def fockFiniteProjection (s : Finset ι) : FockOperator ι := ∑ i ∈ s, matrixUnit i i

lemma fock_finite_projection_apply (s : Finset ι) (x : FockSpace ι) :
    fockFiniteProjection s x = ∑ i ∈ s, x i • ket i := by
  simp only [fockFiniteProjection,ContinuousLinearMap.sum_apply,matrixUnit,rankOne_apply,ket_inner]

lemma fock_finite_projection_coordinate (s : Finset ι) (x : FockSpace ι) (j : ι) :
    fockFiniteProjection s x j = if j ∈ s then x j else 0 := by
  rw [fock_finite_projection_apply]
  simp [lp.coeFn_sum,lp.coeFn_smul,ket_apply]

lemma fock_finite_projection_norm_apply (s : Finset ι) (x : FockSpace ι) :
    ‖fockFiniteProjection s x‖ ≤ ‖x‖ := by
  apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
  intro j
  rw [fock_finite_projection_coordinate]
  split_ifs <;> simp

lemma fock_finite_projection_norm (s : Finset ι) : ‖fockFiniteProjection s‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  simpa using fock_finite_projection_norm_apply s x

lemma fock_finite_projection_adjoint (s : Finset ι) :
    (fockFiniteProjection s).adjoint = fockFiniteProjection s := by
  simp [fockFiniteProjection,matrixUnit]

lemma fock_finite_projection_tendsto (x : FockSpace ι) :
    Tendsto (fun s : Finset ι => fockFiniteProjection s x) atTop (𝓝 x) := by
  have h : HasSum (fun i => x i • ket i) x := (fockBasis ι).hasSum_repr x
  simpa only [fock_finite_projection_apply,HasSum,SummationFilter.unconditional] using h

/-- Actual trace-class compression by the same finite number-basis projection. -/
def fockFiniteCompression (s : Finset ι) : FockTraceClass ι →L[ℂ] FockTraceClass ι :=
  sandwich (fockFiniteProjection s) (fockFiniteProjection s)

lemma fock_finite_compression_norm (s : Finset ι) (T : FockTraceClass ι) :
    ‖fockFiniteCompression s T‖ ≤ ‖T‖ := by
  have hn := fock_finite_projection_norm s
  have h := sandwich_norm_le (fockFiniteProjection s) (fockFiniteProjection s) T
  calc
    _ ≤ ‖fockFiniteProjection s‖*‖T‖*‖fockFiniteProjection s‖ := h
    _ ≤ 1*‖T‖*1 := by gcongr
    _ = ‖T‖ := by ring

lemma fock_finite_compression_rank_one (s : Finset ι) (u v : FockSpace ι) :
    fockFiniteCompression s (rankOneOp u v) =
      rankOneOp (fockFiniteProjection s u) (fockFiniteProjection s v) := by
  rw [fockFiniteCompression,sandwich_rankOne,fock_finite_projection_adjoint]

/-- Two operators with an existing PT relation can use this theorem separately.
No norm estimate for the transposition operation is asserted. -/
theorem fock_finite_compression_tendsto (T : FockTraceClass ι) :
    Tendsto (fun s : Finset ι => fockFiniteCompression s T) atTop (𝓝 T) := by
  obtain ⟨u,v,hs,_,hT⟩ := fock_trace_class_nuclear_series T
  have ht := tendsto_tsum_of_dominated_convergence hs
    (fun k => by
      simp only [fock_finite_compression_rank_one]
      exact rankOneOp_tendsto _ _ _ _ (fock_finite_projection_tendsto (u k))
        (fock_finite_projection_tendsto (v k)))
    (Filter.Eventually.of_forall (fun s k =>
      (fock_finite_compression_norm s (rankOneOp (u k) (v k))).trans_eq (rankOneOp_norm _ _)))
  have he (s : Finset ι) : (∑' k, fockFiniteCompression s (rankOneOp (u k) (v k))) =
      fockFiniteCompression s T := ((fockFiniteCompression s).hasSum hT).tsum_eq
  simpa only [he,hT.tsum_eq] using ht

/-- Exact finite matrix expansion in the original number basis. -/
theorem fock_finite_compression_expansion (s : Finset ι) (T : FockTraceClass ι) :
    fockFiniteCompression s T =
      ∑ i ∈ s, ∑ j ∈ s, (T.val (ket j) i) • rankOneOp (ket i) (ket j) := by
  apply FockTraceClass.ext
  change (fockFiniteProjection s * T.val * fockFiniteProjection s) =
    toOperator (∑ i ∈ s, ∑ j ∈ s, (T.val (ket j) i) • rankOneOp (ket i) (ket j))
  simp only [map_sum,map_smul,toOperator_apply,rankOneOp_val]
  apply operator_ext_ket
  intro k
  apply lp.ext
  funext l
  by_cases hl : l ∈ s <;> by_cases hk : k ∈ s <;>
    simp [ContinuousLinearMap.mul_apply,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
      fock_finite_projection_coordinate,fock_finite_projection_apply,rankOne_apply,ket_inner,ket_apply,
      lp.coeFn_sum,lp.coeFn_smul,hl,hk]

/-- Finite square projections form a cofinal exhaustion of the two-mode basis. -/
lemma finite_square_tendsto :
    Tendsto (fun s : Finset ℕ => s ×ˢ s) atTop (atTop : Filter (Finset (ℕ × ℕ))) := by
  apply tendsto_atTop.2
  intro t
  refine Filter.eventually_atTop.2 ⟨t.image Prod.fst ∪ t.image Prod.snd,?_⟩
  intro s hs p hp
  exact Finset.mem_product.mpr ⟨hs (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p,hp,rfl⟩)),
    hs (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p,hp,rfl⟩))⟩

theorem fock_square_compression_tendsto (T : FockTraceClass (ℕ × ℕ)) :
    Tendsto (fun s : Finset ℕ => fockFiniteCompression (s ×ˢ s) T) atTop (𝓝 T) :=
  (fock_finite_compression_tendsto T).comp finite_square_tendsto

end Inflation.Bosonic

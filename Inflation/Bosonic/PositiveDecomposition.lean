import Inflation.Bosonic.Separability
import Mathlib.Analysis.Convex.Combination

/-! Positive trace-class states are limits, in the SAME trace norm, of
convex combinations of actual normalized pure states. The positive series is
constructed from columns of the CFC square root, not assumed spectrally. -/
noncomputable section
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace
open scoped ComplexOrder ENNReal

/-- Closed convex sets contain probability-weighted convergent sums. Zero
weights do not require the corresponding point to belong to the set. -/
theorem closed_convex_hasSum {α E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hc : Convex ℝ C) (hclosed : IsClosed C)
    (w : α → ℝ) (z : α → E) (hw0 : ∀ i,0≤w i) (hw : HasSum w 1)
    {T : E} (hT : HasSum (fun i=>w i • z i) T)
    (hz : ∀ i,w i≠0 → z i ∈ C) : T ∈ C := by
  classical
  have hwt : Tendsto (fun s : Finset α=>∑ i ∈ s,w i) atTop (𝓝 1) := hw
  have hTt : Tendsto (fun s : Finset α=>∑ i ∈ s,w i • z i) atTop (𝓝 T) := hT
  have hlim : Tendsto (fun s : Finset α=>(∑ i ∈ s,w i)⁻¹ • ∑ i ∈ s,w i • z i)
      atTop (𝓝 T) := by
    simpa only [inv_one,one_smul] using (hwt.inv₀ (by norm_num : (1:ℝ)≠0)).smul hTt
  apply hclosed.mem_of_tendsto hlim
  have hpos : ∀ᶠ s : Finset α in atTop,0<∑ i ∈ s,w i :=
    hwt.eventually (eventually_gt_nhds (by norm_num : (0:ℝ)<1))
  filter_upwards [hpos] with s hs
  let t := s.filter (fun i=>w i≠0)
  have hsum : ∑ i ∈ t,w i=∑ i ∈ s,w i := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi hni
    have hz : w i=0 := by simpa [t,hi] using hni
    exact hz
  have hsumv : ∑ i ∈ t,w i • z i=∑ i ∈ s,w i • z i := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi hni
    have hz : w i=0 := by simpa [t,hi] using hni
    simp [hz]
  rw [← hsumv,Finset.smul_sum]
  simp only [smul_smul]
  apply hc.sum_mem
  · intro i hi
    exact mul_nonneg (inv_nonneg.mpr hs.le) (hw0 i)
  · rw [← Finset.mul_sum,hsum,inv_mul_cancel₀ hs.ne']
  · intro i hi
    exact hz i (Finset.mem_filter.mp hi).2

namespace FockTraceClass

/-- The actual CFC square-root columns form a trace-norm positive series. -/
theorem positive_rank_one_hasSum {ι : Type*} (T : FockTraceClass ι) (hpos : 0≤T.val) :
    HasSum (fun i=>rankOneOp (CFC.sqrt T.val (ket i)) (CFC.sqrt T.val (ket i))) T := by
  let Q := CFC.sqrt T.val
  have hQ : IsFockHilbertSchmidt Q := by
    simpa only [CFC.abs_of_nonneg T.val hpos] using (sqrt_abs_hs T.val T.property).1
  have hqa : Q.adjoint=Q := (CFC.sqrt_nonneg T.val).isSelfAdjoint
  have hprod : Q.comp Q=T.val := by
    exact CFC.sqrt_mul_sqrt_self T.val hpos
  have hs : Summable (fun i=>rankOneOp (Q (ket i)) (Q (ket i))) := by
    apply Summable.of_norm
    simpa only [rankOneOp_norm,IsFockHilbertSchmidt,pow_two] using hQ
  have he : (∑' i,rankOneOp (Q (ket i)) (Q (ket i)))=T := by
    apply FockTraceClass.ext
    apply ContinuousLinearMap.ext
    intro x
    have ht := ((ContinuousLinearMap.apply ℂ (FockSpace ι) x).comp toOperator).hasSum hs.hasSum
    have hbase : HasSum (fun i=>(Q x i) • ket i) (Q x) := (fockBasis ι).hasSum_repr (Q x)
    have hsrc := Q.hasSum hbase
    have hcoef : ∀ i,inner ℂ (Q (ket i)) x=Q x i := by
      intro i
      nth_rw 1 [← hqa]
      rw [ContinuousLinearMap.adjoint_inner_left,ket_inner]
    have htarget : HasSum (fun i=>(Q x i) • Q (ket i)) (T.val x) := by
      rw [← hprod]
      simpa only [map_smul,ContinuousLinearMap.comp_apply] using hsrc
    apply HasSum.unique _ htarget
    simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.apply_apply,toOperator_apply,
      rankOneOp_val,rankOne_apply,hcoef] using ht
  have hfinal := hs.hasSum
  rw [he] at hfinal
  exact hfinal

/-- The weights are derived from the same positive density and sum to one. -/
theorem density_square_root_weights {ι : Type*} (T : FockTraceClass ι) (hT : IsDensity T) :
    HasSum (fun i=>‖CFC.sqrt T.val (ket i)‖^2) 1 := by
  have hs := Complex.reCLM.hasSum (trace.hasSum (positive_rank_one_hasSum T hT.1))
  simpa only [ContinuousLinearMap.comp_apply,rankOneOp_trace,fock_inner_self,
    Complex.reCLM_apply,Complex.ofReal_re,hT.2,Complex.one_re] using hs

end FockTraceClass

/-- Total normalization; at zero this returns zero, whose probability weight
is also zero and is excluded from the convex-combination membership test. -/
def normalizedFock {ι : Type*} (x : FockSpace ι) : FockSpace ι := ((‖x‖⁻¹:ℝ):ℂ) • x

lemma normalized_fock_norm {ι : Type*} (x : FockSpace ι) (hx : x≠0) : ‖normalizedFock x‖=1 := by
  simp only [normalizedFock,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x))]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)

namespace FockTraceClass

lemma rank_one_real_smul {ι : Type*} (a : ℝ) (x : FockSpace ι) :
    rankOneOp ((a:ℂ) • x) ((a:ℂ) • x)=(a^2) • rankOneOp x x := by
  apply FockTraceClass.ext
  apply ContinuousLinearMap.ext
  intro y
  simp only [rankOneOp_val,val_real_smul,rankOne_apply,inner_smul_left,
    smul_smul,Complex.star_def,Complex.conj_ofReal,ContinuousLinearMap.smul_apply]
  congr 1
  push_cast
  ring

lemma normalized_rank_one_weight {ι : Type*} (x : FockSpace ι) :
    ‖x‖^2 • rankOneOp (normalizedFock x) (normalizedFock x)=rankOneOp x x := by
  by_cases hx : x=0
  · subst x
    apply FockTraceClass.ext
    rw [val_real_smul]
    simp [normalizedFock]
  · rw [normalizedFock,rank_one_real_smul,smul_smul]
    have h : ‖x‖^2*(‖x‖⁻¹)^2=1 := by field_simp [norm_ne_zero_iff.mpr hx]
    rw [h,one_smul]

def pureStates (ι : Type*) : Set (FockTraceClass ι) :=
  {T | ∃ x : FockSpace ι, ‖x‖=1 ∧ T=rankOneOp x x}

/-- Every actual density operator lies in the trace-norm closed convex hull
of actual pure states. No compact spectral theorem is inserted as a hypothesis. -/
theorem density_mem_closedConvexHull_pure {ι : Type*} (T : FockTraceClass ι) (hT : IsDensity T) :
    T ∈ closedConvexHull ℝ (pureStates ι) := by
  let u := fun i=>CFC.sqrt T.val (ket i)
  apply closed_convex_hasSum convex_closedConvexHull isClosed_closedConvexHull
    (fun i=>‖u i‖^2) (fun i=>rankOneOp (normalizedFock (u i)) (normalizedFock (u i)))
    (fun _=>sq_nonneg _) (density_square_root_weights T hT)
  · simpa only [normalized_rank_one_weight] using positive_rank_one_hasSum T hT.1
  · intro i hi
    apply subset_closedConvexHull
    refine ⟨normalizedFock (u i),normalized_fock_norm _ ?_,rfl⟩
    intro h
    simp [h] at hi

end FockTraceClass
end Inflation.Bosonic

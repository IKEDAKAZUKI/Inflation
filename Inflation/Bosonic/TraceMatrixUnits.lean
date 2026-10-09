import Inflation.Bosonic.SeparablePPT

/-! Finite Fock matrix units determine continuous trace-class maps. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace
open scoped ComplexOrder ENNReal
namespace FockTraceClass

lemma rankOneOp_add_left {ι : Type*} (u v z : FockSpace ι) :
    rankOneOp (u+v) z = rankOneOp u z + rankOneOp v z := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro x
  simp only [rankOneOp_val,val_add,ContinuousLinearMap.add_apply,rankOne_apply,smul_add]

lemma rankOneOp_add_right {ι : Type*} (u v z : FockSpace ι) :
    rankOneOp u (v+z) = rankOneOp u v + rankOneOp u z := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro x
  simp only [rankOneOp_val,val_add,ContinuousLinearMap.add_apply,rankOne_apply,inner_add_left,add_smul]
lemma rankOneOp_smul_left {ι : Type*} (c : ℂ) (u v : FockSpace ι) :
    rankOneOp (c • u) v = c • rankOneOp u v := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro x
  simp only [rankOneOp_val,val_smul,ContinuousLinearMap.smul_apply,rankOne_apply,smul_smul,mul_comm]

lemma rankOneOp_smul_right {ι : Type*} (c : ℂ) (u v : FockSpace ι) :
    rankOneOp u (c • v) = star c • rankOneOp u v := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro x
  simp only [rankOneOp_val,val_smul,ContinuousLinearMap.smul_apply,rankOne_apply,inner_smul_left,smul_smul]
  rfl

@[simp] lemma rankOneOp_zero_left {ι : Type*} (v : FockSpace ι) : rankOneOp 0 v = 0 := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro x
  simp [rankOneOp,rankOne_apply]

@[simp] lemma rankOneOp_zero_right {ι : Type*} (u : FockSpace ι) : rankOneOp u 0 = 0 := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro x
  simp [rankOneOp,rankOne_apply]
lemma rankOneOp_sum_left {ι α : Type*} (s : Finset α) (u : α → FockSpace ι) (v : FockSpace ι) :
    rankOneOp (∑ i ∈ s,u i) v = ∑ i ∈ s,rankOneOp (u i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp only [Finset.sum_insert ha,rankOneOp_add_left,ih]

lemma rankOneOp_sum_right {ι α : Type*} (s : Finset α) (u : FockSpace ι) (v : α → FockSpace ι) :
    rankOneOp u (∑ i ∈ s,v i) = ∑ i ∈ s,rankOneOp u (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp only [Finset.sum_insert ha,rankOneOp_add_right,ih]

/-- Exact finite expansion, conjugating the bra coefficient. -/
theorem rankOneOp_finiteKet {ι : Type*} (s t : Finset ι) (u v : FockSpace ι) :
    rankOneOp (finiteKet s u) (finiteKet t v) =
      ∑ i ∈ s,∑ j ∈ t,(u i * star (v j)) • rankOneOp (ket i) (ket j) := by
  unfold finiteKet
  rw [rankOneOp_sum_left]
  apply Finset.sum_congr rfl
  intro i hi
  rw [rankOneOp_smul_left,rankOneOp_sum_right,Finset.smul_sum]
  simp only [rankOneOp_smul_right,smul_smul]

lemma rankOneOp_sub_decomposition {ι : Type*} (u v x y : FockSpace ι) :
    rankOneOp u v - rankOneOp x y = rankOneOp (u-x) v + rankOneOp x (v-y) := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro z
  simp only [rankOneOp_val,val_sub,val_add,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.add_apply,rankOne_apply,inner_sub_left,sub_smul,smul_sub]
  abel
lemma rankOneOp_difference_bound {ι : Type*} (u v x y : FockSpace ι) :
    ‖rankOneOp u v - rankOneOp x y‖ ≤ ‖u-x‖*‖v‖ + ‖x‖*‖v-y‖ := by
  rw [rankOneOp_sub_decomposition]
  exact (norm_add_le _ _).trans_eq (by rw [rankOneOp_norm,rankOneOp_norm])

/-- Convergence of both vectors gives trace-norm convergence, also for
nonpositive off-diagonal rank-one operators. -/
theorem rankOneOp_tendsto {ι α : Type*} {F : Filter α}
    (u v : α → FockSpace ι) (x y : FockSpace ι)
    (hu : Tendsto u F (𝓝 x)) (hv : Tendsto v F (𝓝 y)) :
    Tendsto (fun a => rankOneOp (u a) (v a)) F (𝓝 (rankOneOp x y)) := by
  have hu0 := tendsto_iff_norm_sub_tendsto_zero.mp hu
  have hv0 := tendsto_iff_norm_sub_tendsto_zero.mp hv
  have hb : Tendsto (fun a => ‖u a-x‖*‖v a‖ + ‖x‖*‖v a-y‖) F (𝓝 0) := by
    simpa only [zero_mul,mul_zero,zero_add] using (hu0.mul hv.norm).add (hv0.const_mul ‖x‖)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _) (fun a => rankOneOp_difference_bound _ _ _ _) hb

/-- Equality on finite Fock matrix units determines a bounded linear map
on the entire trace class, not just diagonal or density inputs. -/
theorem trace_map_ext_matrix_units {ι E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (F G : FockTraceClass ι →L[ℂ] E)
    (h : ∀ i j,F (rankOneOp (ket i) (ket j)) = G (rankOneOp (ket i) (ket j))) : F=G := by
  have hr : ∀ u v : FockSpace ι,F (rankOneOp u v)=G (rankOneOp u v) := by
    intro u v
    have ht := rankOneOp_tendsto (fun s : Finset ι => finiteKet s u)
      (fun s : Finset ι => finiteKet s v) u v (finite_ket_tendsto u) (finite_ket_tendsto v)
    have hf := F.continuous.tendsto (rankOneOp u v) |>.comp ht
    have hg := G.continuous.tendsto (rankOneOp u v) |>.comp ht
    have he : ∀ s : Finset ι,F (rankOneOp (finiteKet s u) (finiteKet s v)) =
        G (rankOneOp (finiteKet s u) (finiteKet s v)) := by
      intro s
      simp only [rankOneOp_finiteKet,map_sum,map_smul,h]
    exact tendsto_nhds_unique (hf.congr' (Filter.Eventually.of_forall he)) hg
  apply ContinuousLinearMap.ext
  intro T
  obtain ⟨u,v,hs,hb,ht⟩ := fock_trace_class_nuclear_series T
  have hf := F.hasSum ht
  have hg := G.hasSum ht
  simp only [hr] at hf
  exact hf.unique hg

end FockTraceClass
end Inflation.Bosonic

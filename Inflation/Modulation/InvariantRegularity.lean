import Inflation.Modulation.RowInvariant

/-! Regularity of the row invariant, including zero modulation. Expressing
the invariant as the norm of a smooth complex quotient handles that boundary. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Modulation
open Features Filter Topology Set
open scoped NNReal

def rowQuadratic (w : Row4) : ℂ :=
  ((rowSq (systemRow w)-rowSq (environmentRow w)) : ℝ)+
    ((2*rowDot (systemRow w) (environmentRow w)) : ℝ)*Complex.I

def normalizedQuadratic (w : Row4) : ℂ := (rowMass w)⁻¹ • rowQuadratic w

theorem rowMass_nonneg (w : Row4) : 0≤rowMass w :=
  add_nonneg (rowSq_nonneg _) (rowSq_nonneg _)

theorem rowInvariant_eq_complex_norm (w : Row4) :
    rowInvariant w=‖normalizedQuadratic w‖ := by
  have hn : ‖rowQuadratic w‖=Real.sqrt
      ((rowSq (systemRow w)-rowSq (environmentRow w))^2+
        4*(rowDot (systemRow w) (environmentRow w))^2) := by
    rw [Complex.norm_def]
    congr 1
    simp [rowQuadratic,Complex.normSq_apply]
    ring
  rw [rowInvariant_formula,normalizedQuadratic,norm_smul,norm_inv,Real.norm_eq_abs,
    abs_of_nonneg (rowMass_nonneg w),hn]
  ring

theorem normalizedQuadratic_contDiffAt (w : Row4) (hw : w ≠ 0) :
    ContDiffAt ℝ 1 normalizedQuadratic w := by
  have hd : ContDiffAt ℝ 1 (fun v : Row4 => (rowMass v)⁻¹) w := by
    apply ContDiffAt.inv
    · unfold rowMass rowTotal rowSq rowDot systemRow environmentRow
      fun_prop
    · exact (rowMass_pos w hw).ne'
  have hs : ContDiffAt ℝ 1 (fun v : Row4 => rowSq (systemRow v)-rowSq (environmentRow v)) w := by
    unfold rowSq rowDot systemRow environmentRow
    fun_prop
  have ht : ContDiffAt ℝ 1 (fun v : Row4 => 2*rowDot (systemRow v) (environmentRow v)) w := by
    unfold rowDot systemRow environmentRow
    fun_prop
  have hp : ContDiffAt ℝ 1 rowQuadratic w := by
    have hs' := Complex.ofRealCLM.contDiff.contDiffAt.comp w hs
    have ht' := Complex.ofRealCLM.contDiff.contDiffAt.comp w ht
    exact hs'.add (ht'.mul contDiffAt_const)
  exact ContDiffAt.smul (𝕜' := ℝ) hd hp

/-- Local Lipschitz regularity used in the finite-scale modulation estimate. -/
theorem rowInvariant_locally_lipschitz (w : Row4) (hw : w ≠ 0) :
    ∃ K : ℝ≥0,∃ s ∈ 𝓝 w,LipschitzOnWith K rowInvariant s := by
  obtain ⟨K,s,hs,hK⟩ := (normalizedQuadratic_contDiffAt w hw).exists_lipschitzOnWith
  refine ⟨K,s,hs,LipschitzOnWith.of_dist_le_mul (fun u hu v hv => ?_)⟩
  rw [rowInvariant_eq_complex_norm,rowInvariant_eq_complex_norm]
  exact (dist_norm_norm_le _ _).trans (by simpa only [dist_eq_norm] using hK.dist_le_mul u hu v hv)

/-- A quantitative neighborhood estimate also valid when A(w)=0. -/
theorem rowInvariant_local_error (w : Row4) (hw : w ≠ 0) :
    ∃ C epsilon : ℝ,0≤C ∧ 0<epsilon ∧
      ∀ v : Row4,‖v-w‖<epsilon → |rowInvariant v-rowInvariant w|≤C*‖v-w‖ := by
  obtain ⟨K,s,hs,hK⟩ := rowInvariant_locally_lipschitz w hw
  obtain ⟨epsilon,he,heps⟩ := Metric.mem_nhds_iff.mp hs
  refine ⟨K,epsilon,K.coe_nonneg,he,?_⟩
  intro v hv
  have hv' : v ∈ s := heps (by simpa only [Metric.mem_ball,dist_eq_norm] using hv)
  have hw' : w ∈ s := mem_of_mem_nhds hs
  simpa only [dist_eq_norm,Real.norm_eq_abs] using hK.dist_le_mul v hv' w hw'

/-- The finite-feature and finite-observation errors remain separate. The
row-level estimate is an explicit analytic input to this transfer theorem. -/
theorem two_scale_error_transfer (L : Row4) (hL : L ≠ 0) :
    ∃ C epsilon : ℝ,0≤C ∧ 0<epsilon ∧
    ∀ (w : Row4) (eUV eLate : ℝ),
      ‖w-L‖≤eUV+eLate → eUV+eLate<epsilon →
      |rowInvariant w-rowInvariant L|≤C*eUV+C*eLate := by
  obtain ⟨C,epsilon,hC,he,hbound⟩ := rowInvariant_local_error L hL
  refine ⟨C,epsilon,hC,he,?_⟩
  intro w eUV eLate hw heps
  calc
    _ ≤ C*‖w-L‖ := hbound w (hw.trans_lt heps)
    _ ≤ C*(eUV+eLate) := mul_le_mul_of_nonneg_left hw hC
    _ = _ := by ring

end Inflation.Modulation

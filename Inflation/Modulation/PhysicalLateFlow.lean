import Inflation.Modulation.LateConvergence

/-! The physical late limit is constructed from the same normalized W. The
comparison uses an exact change of variables, rather than supplied late data. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Modulation
open MeasureTheory Set Filter Topology Features
open scoped Matrix.Norms.L2Operator

theorem lateScaling_hasDerivAt (x : ℝ) :
    HasDerivAt lateScaling (lateScalingDerivative x) x := by
  apply hasDerivAt_pi.mpr
  rintro ⟨i,j⟩
  apply hasDerivAt_pi.mpr
  rintro ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp only [lateScaling,lateScalingDerivative,Matrix.diagonal,Prod.mk.injEq,
      and_true,and_false,ite_true,ite_false]
  all_goals first | exact hasDerivAt_const x 0 | exact hasDerivAt_id x |
    convert! (hasDerivAt_id x).pow 2 using 1 <;> norm_num

def physicalLateMatrix (W : ℝ → Mat4) (s : ℝ) : Mat4 :=
  lateScaling (Real.exp (-s))*W (Real.exp (-s))

theorem physicalLateMatrix_hasDerivAt (r m : ℝ) (W : ℝ → Mat4)
    (hW : NormalizedPhysicalFlow r m W) (s : ℝ) :
    HasDerivAt (physicalLateMatrix W)
      ((-lateResidue r m-Real.exp (-2*s) • latePerturbation)*physicalLateMatrix W s) s := by
  let x := Real.exp (-s)
  have hx : 0<x := Real.exp_pos _
  have hd := (lateScaling_hasDerivAt x).mul (normalized_physical_flow_classical r m hW hx)
  have he := original_late_rescaling r m x hx.ne'
  have hflow := hd.scomp s (((hasDerivAt_id s).neg).exp)
  have hx2 : x^2=Real.exp (-2*s) := by
    dsimp [x]
    rw [pow_two,← Real.exp_add]
    congr 1
    ring
  have hder : (-x) • (lateScalingDerivative x*W x+
      lateScaling x*(msGenerator x r (physicalMassSq r m)*W x))=
      (-lateResidue r m-Real.exp (-2*s) • latePerturbation)*(lateScaling x*W x) := by
    calc
      _ = -(x • (lateScalingDerivative x+lateScaling x*msGenerator x r (physicalMassSq r m))*W x) := by
        simp only [neg_smul,smul_add,Matrix.smul_mul,add_mul,mul_assoc,neg_add_rev]
        abel
      _ = -(((lateResidue r m+x^2 • latePerturbation)*lateScaling x)*W x) := by rw [he]
      _ = _ := by rw [hx2];noncomm_ring
  convert! hflow using 1
  simpa only [id_eq,Pi.neg_apply,mul_neg_one,physicalLateMatrix,x] using hder.symm

def physicalLateColumn (W : ℝ → Mat4) (j : Phase) (s : ℝ) : Row4 :=
  fun i => physicalLateMatrix W s i j

theorem physicalLateColumn_hasDerivAt (r m : ℝ) (W : ℝ → Mat4)
    (hW : NormalizedPhysicalFlow r m W) (j : Phase) (s : ℝ) :
    HasDerivAt (physicalLateColumn W j)
      ((-lateResidue r m).mulVec (physicalLateColumn W j s)+
        Real.exp (-2*s) • ((-latePerturbation).mulVec (physicalLateColumn W j s))) s := by
  have hcol : HasDerivAt (physicalLateColumn W j)
      (fun i => ((-lateResidue r m-Real.exp (-2*s) • latePerturbation)*physicalLateMatrix W s) i j) s :=
    hasDerivAt_pi.mpr (fun i => hasDerivAt_pi.mp
      (hasDerivAt_pi.mp (physicalLateMatrix_hasDerivAt r m W hW s) i) j)
  have hmul (A : Mat4) : (fun i => (A*physicalLateMatrix W s) i j)=A.mulVec (physicalLateColumn W j s) := by
    funext i
    rfl
  rw [hmul,Matrix.sub_mulVec,Matrix.smul_mulVec] at hcol
  simpa only [sub_eq_add_neg,Matrix.neg_mulVec,smul_neg,neg_smul] using hcol

/-- Each original column has a constructed center limit. -/
theorem physical_late_column_limit (r m : ℝ) (hr : r ≠ 0) (W : ℝ → Mat4)
    (hW : NormalizedPhysicalFlow r m W) (j : Phase) :
    ∃ c : ℝ,Tendsto (physicalLateColumn W j) atTop (𝓝 (packRow c 0 0 0)) := by
  let y := fun s => lateCoordinates r m (physicalLateColumn W j s)
  have hy : LatePerturbedSolution r m y := fun s _ =>
    lateCoordinates_hasDerivAt r m hr (physicalLateColumn W j) s
      (physicalLateColumn_hasDerivAt r m W hW j s)
  obtain ⟨c,hc⟩ := late_solution_center_limit r m hr y hy
  have hcont : Continuous (inverseLateCoordinates r m) :=
    (inverseLateCoordinatesLinear r m).toContinuousLinearMap.continuous
  have ht := (hcont.tendsto (packRow c 0 0 0)).comp hc
  refine ⟨c,?_⟩
  have hi : (inverseLateCoordinates r m) ∘ y=physicalLateColumn W j :=
    funext (fun t => inverseLateCoordinates_inverse r m (physicalLateColumn W j t))
  have hzero : inverseLateCoordinates r m (packRow c 0 0 0)=packRow c 0 0 0 := by
    simp [inverseLateCoordinates,packRow]
  rw [hi,hzero] at ht
  exact ht

/-- The scaled curvature row has an actual limit for every physical W.
Its eventual nonzero normalization is handled by the adjoint pairing. -/
theorem physical_late_row_limit_exists (r m : ℝ) (hr : r ≠ 0) (W : ℝ → Mat4)
    (hW : NormalizedPhysicalFlow r m W) :
    ∃ L : Row4,Tendsto (fun ell => ell • observeRow (W ell)) (𝓝[>] (0:ℝ)) (𝓝 L) := by
  choose c hc using physical_late_column_limit r m hr W hW
  have htime : Tendsto (fun ell : ℝ => -Real.log ell) (𝓝[>] (0:ℝ)) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  refine ⟨c,?_⟩
  apply tendsto_pi_nhds.mpr
  intro j
  have hj := (continuous_apply q).tendsto (packRow (c j) 0 0 0) |>.comp (hc j)
  have hh := hj.comp htime
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with ell hell
  change physicalLateColumn W j (-Real.log ell) q=ell*W ell q j
  dsimp [physicalLateColumn,physicalLateMatrix]
  rw [neg_neg,Real.exp_log hell]
  simp [lateScaling,observeRow,Matrix.mul_apply,Matrix.diagonal,q]

end Inflation.Modulation

import Inflation.Modulation.ScaledAdjoint
import Inflation.Modulation.PhysicalLateFlow
import Inflation.Modulation.ConditionalCompletion

/-! The constant pairing identifies the same Fourier adjoint, its removable
normalization, and the late functional of the same physical fundamental matrix. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Modulation
open Filter Topology Set Features
open scoped Matrix.Norms.L2Operator

 theorem physical_scaled_matrix_limit_exists (r m : ℝ) (hr : r ≠ 0)
    (W : ℝ → Mat4) (hW : NormalizedPhysicalFlow r m W) :
    ∃ L : Row4,Tendsto (fun x => lateScaling x*W x) (𝓝[>] (0:ℝ)) (𝓝 (matrixFromRow L)) := by
  choose c hc using physical_late_column_limit r m hr W hW
  have htime : Tendsto (fun x : ℝ => -Real.log x) (𝓝[>] (0:ℝ)) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  refine ⟨c,?_⟩
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  have h := ((continuous_apply i).tendsto (packRow (c j) 0 0 0)).comp ((hc j).comp htime)
  have he : packRow (c j) 0 0 0 i=matrixFromRow c i j := by
    rcases i with ⟨a,b⟩
    fin_cases a <;> fin_cases b <;> simp [packRow,matrixFromRow,q]
  rw [he] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  change physicalLateColumn W j (-Real.log x) i=(lateScaling x*W x) i j
  simp only [physicalLateColumn,physicalLateMatrix,neg_neg,Real.exp_log hx]

 theorem scaled_matrix_curvature_limit (W : ℝ → Mat4) (L : Row4)
    (hL : Tendsto (fun x => lateScaling x*W x) (𝓝[>] (0:ℝ)) (𝓝 (matrixFromRow L))) :
    Tendsto (fun x => x • observeRow (W x)) (𝓝[>] (0:ℝ)) (𝓝 L) := by
  have hc : Continuous observeRow := by unfold observeRow;fun_prop
  have h := (hc.tendsto (matrixFromRow L)).comp hL
  rw [observe_matrixFromRow] at h
  convert! h using 1
  funext x j
  simp [observeRow,lateScaling,Matrix.diagonal_mul,q,Pi.smul_apply,smul_eq_mul]

 def physicalPairingRow (r m : ℝ) (W : ℝ → Mat4) : Row4 :=
  fun j => rowPairing (actualAdjoint r m 1) (fun i => W 1 i j)

 theorem scaled_pairing_identity (r m x : ℝ) (hx : x ≠ 0) (A : Mat4) (j : Phase) :
    rowPairing (scaledActualAdjoint r m x) (fun i => (lateScaling x*A) i j)=
      rowPairing (actualAdjoint r m x) (fun i => A i j) := by
  unfold rowPairing
  apply Finset.sum_congr rfl
  intro i _
  simp only [scaledActualAdjoint,lateScaling,Matrix.diagonal_mul]
  split_ifs <;> field_simp

 theorem physicalPairingRow_eq_scaled_late (r m : ℝ) (hr : r ≠ 0)
    (W : ℝ → Mat4) (hW : NormalizedPhysicalFlow r m W) (L : Row4)
    (hL : Tendsto (fun x => lateScaling x*W x) (𝓝[>] (0:ℝ)) (𝓝 (matrixFromRow L))) :
    physicalPairingRow r m W=actualNormalization r m • L := by
  funext j
  have hc : Continuous (fun p : Row4 × Mat4 => rowPairing p.1 (fun i => p.2 i j)) := by
    unfold rowPairing
    fun_prop
  have h := (hc.tendsto (actualNormalization r m • lateLeft r m,matrixFromRow L)).comp
    ((scaledActualAdjoint_limit r m hr).prodMk_nhds hL)
  have hvalue : rowPairing (actualNormalization r m • lateLeft r m) (fun i => matrixFromRow L i j)=
      actualNormalization r m*L j := by
    simp [rowPairing,matrixFromRow,Pi.smul_apply,smul_eq_mul]
  rw [hvalue] at h
  have hconst : Tendsto (fun _ : ℝ => physicalPairingRow r m W j) (𝓝[>] (0:ℝ))
      (𝓝 (actualNormalization r m*L j)) := by
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    change rowPairing (scaledActualAdjoint r m x) (fun i => (lateScaling x*W x) i j)=_
    rw [scaled_pairing_identity r m x (ne_of_gt hx) (W x) j]
    exact actualAdjoint_physical_pairing r m hr W hW j hx (by norm_num)
  exact tendsto_nhds_unique tendsto_const_nhds hconst

 theorem dualRow_eq_vecMul (L : Row4) (W : ℝ → Mat4) (x : ℝ) :
    dualRow L W x=Matrix.vecMul L (W x)⁻¹ := by
  funext j
  simp [dualRow,observeRow,matrixFromRow,Matrix.mul_apply,Matrix.vecMul,dotProduct]

 theorem dualRow_smul (a : ℝ) (L : Row4) (W : ℝ → Mat4) (x : ℝ) :
    dualRow (a • L) W x=a • dualRow L W x := by
  simp only [dualRow_eq_vecMul,Matrix.smul_vecMul]

 @[simp] theorem dualRow_zero (W : ℝ → Mat4) (x : ℝ) : dualRow 0 W x=0 := by
  simp [dualRow_eq_vecMul]

 theorem physicalPairingRow_reconstruction (r m : ℝ) (hr : r ≠ 0)
    (W : ℝ → Mat4) (hW : NormalizedPhysicalFlow r m W) (x : ℝ) (hx : 0<x) :
    actualAdjoint r m x=dualRow (physicalPairingRow r m W) W x := by
  have hp : Matrix.vecMul (actualAdjoint r m x) (W x)=physicalPairingRow r m W := by
    funext j
    exact actualAdjoint_physical_pairing r m hr W hW j hx (by norm_num)
  rw [dualRow_eq_vecMul,← hp,Matrix.vecMul_vecMul,
    paperSymplectic_mul_inv (hW.2.2.1 x hx),Matrix.vecMul_one]

 theorem actualAdjoint_late_identification (r m : ℝ) (hr : r ≠ 0)
    (W : ℝ → Mat4) (hW : NormalizedPhysicalFlow r m W) (L : Row4)
    (hL : Tendsto (fun x => lateScaling x*W x) (𝓝[>] (0:ℝ)) (𝓝 (matrixFromRow L))) :
    ∀ x>0,actualAdjoint r m x=actualNormalization r m • dualRow L W x := by
  intro x hx
  rw [physicalPairingRow_reconstruction r m hr W hW x hx,
    physicalPairingRow_eq_scaled_late r m hr W hW L hL,dualRow_smul]

end Inflation.Modulation

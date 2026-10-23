import Inflation.Modulation.RowInvariant
import Inflation.Symplectic.NormalizedLimit
import Inflation.Symplectic.LocalEvolution
import Inflation.Ultraviolet.InteractionFrame

/-! E25-E27. The inner preparation limit follows from the same normalized
fundamental matrix. The outer limit is transferred from the independently
specified late response row, with the order of limits kept explicit. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Modulation
open Features Filter Topology Set
open scoped Matrix.Norms.L2Operator

def relativeResponse (W : ℝ → Mat4) (ell t : ℝ) : ℝ :=
  rowInvariant (observeRow (fundamentalFlow W ell t))

theorem physical_free_row_rotation (S : Mat4) (phi : ℝ) :
    curvatureRow (S*freeRotation4 phi)=rotateRow (curvatureRow S) phi ∧
    entropyRow (S*freeRotation4 phi)=rotateRow (entropyRow S) phi := by
  constructor <;> funext i <;> fin_cases i <;>
    simp [curvatureRow,entropyRow,freeRotation4,rotateRow,omega4,Mat2.omega,
      Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two] <;> ring

theorem rowInvariant_freeRotation (S : Mat4) (phi : ℝ) :
    rowInvariant (observeRow (S*freeRotation4 phi))=rowInvariant (observeRow S) := by
  have h := physical_free_row_rotation S phi
  change 2*envelopeAmplitude (curvatureRow (S*freeRotation4 phi))
    (entropyRow (S*freeRotation4 phi))=2*envelopeAmplitude (curvatureRow S) (entropyRow S)
  rw [h.1,h.2,common_free_rotation_amplitude]

theorem free_rotation_inverse (phi : ℝ) :
    (freeRotation4 phi)⁻¹=freeRotation4 (-phi) := by
  have ht : (freeRotation4 phi).transpose=freeRotation4 (-phi) := by
    rw [freeRotation4_transpose]
    simp [freeRotation4]
  apply Matrix.inv_eq_left_inv
  rw [← ht]
  exact freeRotation4_orthogonal phi

/-- Exact cancellation of both preparation-side compact rotations in E26. -/
theorem normalized_response_identity (d : UVKernelData) (F : ℝ → Mat4)
    (W : ℝ → Mat4) (hW : ∀ t,W t=d.rawFrame t*F t) (ell t : ℝ) :
    relativeResponse W ell t=rowInvariant (observeRow (W ell*(F t)⁻¹)) := by
  unfold relativeResponse fundamentalFlow
  rw [hW t,UVKernelData.rawFrame,Matrix.mul_inv_rev,Matrix.mul_inv_rev]
  change rowInvariant (observeRow (W ell*((F t)⁻¹*((bsRotation4 (d.theta t))⁻¹*
    (freeRotation4 (t-d.xStar))⁻¹))))=_
  rw [bsRotation4_inv,free_rotation_inverse]
  rw [← mul_assoc,← mul_assoc,rowInvariant_freeRotation,rowInvariant_beamSplitter]

/-- Inner UV limit at every fixed positive final scale, from the original
normalized W. F and its pointwise inverse are derived from W. -/
theorem preparation_limit (d : UVKernelData) (W : ℝ → Mat4)
    (hW : ∀ x>0,IsPaperSymplectic (W x))
    (hnormal : Tendsto (fun t => (d.rawFrame t)⁻¹*W t) atTop (𝓝 (1:Mat4)))
    (ell : ℝ) (hell : 0<ell) :
    Tendsto (relativeResponse W ell) atTop (𝓝 (rowInvariant (observeRow (W ell)))) := by
  let F := fun t => (d.rawFrame t)⁻¹*W t
  have hFsym : ∀ t>0,IsPaperSymplectic (F t) := fun t ht =>
    paperSymplectic_mul (paperSymplectic_inverse (uv_rawFrame_symplectic d t)) (hW t ht)
  have hF : ∀ t,W t=d.rawFrame t*F t := by
    intro t
    dsimp [F]
    rw [← mul_assoc,paperSymplectic_mul_inv (uv_rawFrame_symplectic d t),one_mul]
  have hinv := normalized_symplectic_inverse_tendsto hFsym hnormal
  have hprod : Tendsto (fun t => W ell*(F t)⁻¹) atTop (𝓝 (W ell)) := by
    simpa only [mul_one] using (tendsto_const_nhds.mul hinv)
  have hobs : Continuous observeRow := by unfold observeRow; fun_prop
  have hrow := (hobs.tendsto (W ell)).comp hprod
  have hA := (rowInvariant_continuousAt _ (observed_row_ne_zero _ (hW ell hell))).tendsto.comp hrow
  simpa only [Function.comp_def,← normalized_response_identity d F W hF ell] using hA

/-- E27 transfers a nonzero late-row limit to the UV amplitude, keeping the
positive one-sided observation limit. -/
theorem late_invariant_limit (W : ℝ → Mat4) (L : Row4) (hL : L ≠ 0)
    (hW : ∀ x>0,IsPaperSymplectic (W x))
    (hlate : Tendsto (fun ell => ell • observeRow (W ell)) (𝓝[>] (0:ℝ)) (𝓝 L)) :
    Tendsto (fun ell => rowInvariant (observeRow (W ell))) (𝓝[>] (0:ℝ)) (𝓝 (rowInvariant L)) := by
  have h := (rowInvariant_continuousAt L hL).tendsto.comp hlate
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with ell hell
  exact rowInvariant_scale _ (observed_row_ne_zero _ (hW ell hell)) ell (ne_of_gt hell)

/-- Ordered-limit reduction. The remaining analytic identification is exposed
as the value of A(L), rather than built into the definition of the response. -/
theorem ordered_limit_reduction (d : UVKernelData) (W : ℝ → Mat4) (L : Row4) (hL : L ≠ 0)
    (hW : ∀ x>0,IsPaperSymplectic (W x))
    (hnormal : Tendsto (fun t => (d.rawFrame t)⁻¹*W t) atTop (𝓝 (1:Mat4)))
    (hlate : Tendsto (fun ell => ell • observeRow (W ell)) (𝓝[>] (0:ℝ)) (𝓝 L)) :
    (∀ ell>0,Tendsto (relativeResponse W ell) atTop (𝓝 (rowInvariant (observeRow (W ell))))) ∧
    Tendsto (fun ell => rowInvariant (observeRow (W ell))) (𝓝[>] (0:ℝ)) (𝓝 (rowInvariant L)) :=
  ⟨fun ell hell => preparation_limit d W hW hnormal ell hell,late_invariant_limit W L hL hW hlate⟩

end Inflation.Modulation

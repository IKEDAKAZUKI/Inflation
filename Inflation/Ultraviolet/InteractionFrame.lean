import Inflation.Ultraviolet.Rotations
import Inflation.Symplectic.RawGauge

namespace Inflation
open MeasureTheory Set Filter Topology
open scoped Matrix.Norms.L2Operator ComplexOrder

noncomputable def UVKernelData.freeFrame (d : UVKernelData) (x : ℝ) : Mat4 :=
  freeRotation4 (x - d.xStar)

noncomputable def UVKernelData.rawFrame (d : UVKernelData) (x : ℝ) : Mat4 :=
  d.freeFrame x * bsRotation4 (d.theta x)

/-- Undo precisely the interaction-picture conjugation in the manuscript. -/
noncomputable def UVKernelData.rawGenerator (d : UVKernelData) (x : ℝ) : Mat4 :=
  -omega4 + d.freeFrame x * d.Gtilde x * (d.freeFrame x).transpose

theorem uv_freeFrame_hasDerivAt (d : UVKernelData) (x : ℝ) :
    HasDerivAt d.freeFrame (-omega4 * d.freeFrame x) x := by
  have hshift : HasDerivAt (fun u : ℝ => u-d.xStar) (1:ℝ) x :=
    (hasDerivAt_id x).sub_const d.xStar
  have h := (freeRotation4_hasDerivAt (x-d.xStar)).scomp x hshift
  change HasDerivAt (freeRotation4 ∘ (fun u : ℝ => u-d.xStar))
    (-omega4 * freeRotation4 (x-d.xStar)) x
  rw [one_smul] at h
  exact h

theorem uv_rawFrame_orthogonal (d : UVKernelData) (x : ℝ) :
    (d.rawFrame x).transpose * d.rawFrame x = 1 := by
  unfold UVKernelData.rawFrame
  rw [Matrix.transpose_mul]
  calc
    _ = (bsRotation4 (d.theta x)).transpose *
        ((d.freeFrame x).transpose * d.freeFrame x) * bsRotation4 (d.theta x) := by noncomm_ring
    _ = 1 := by
      have hu : (d.freeFrame x).transpose*d.freeFrame x=1 := freeRotation4_orthogonal (x-d.xStar)
      rw [hu, Matrix.mul_one]
      exact BS4.rotation4_orthogonal (d.theta x)

theorem uv_rawFrame_symplectic (d : UVKernelData) (x : ℝ) :
    IsPaperSymplectic (d.rawFrame x) :=
  paperSymplectic_mul (freeRotation4_symplectic (x-d.xStar)) (bsRotation4_symplectic (d.theta x))

/-- Cancellation follows from the actual rotated kernels. -/
theorem uv_rotation_kernel_cancellation (d : UVKernelData) (x : ℝ) :
    bsRotation4 (d.theta x) * (d.KoscRot x + d.KremRot x) =
      ((1/x) • d.Kosc x + d.Krem x) * bsRotation4 (d.theta x) := by
  simp only [UVKernelData.KoscRot, UVKernelData.KremRot, rotateKernel,
    Matrix.mul_add, Matrix.add_mul]
  simp only [← mul_assoc, bsRotation4_mul_neg, one_mul]

/-- The requested frame-derivative identity is derived from explicit rotations,
phase differentiation and the interaction-generator decomposition. -/
theorem uv_rawFrame_hasDerivAt {d : UVKernelData} {xMin cK x : ℝ}
    (h : UVHypotheses d xMin cK)
    (hc : ContinuousOn (fun u => d.r u / u) (Ioi xMin)) (hx : xMin < x) :
    HasDerivAt d.rawFrame
      (d.rawGenerator x * d.rawFrame x - d.rawFrame x * (d.KoscRot x+d.KremRot x)) x := by
  have hb0 := (bsRotation4_hasDerivAt (d.theta x)).scomp x
    (dressingAngle_derivative_on_domain h hc hx)
  have hb : HasDerivAt (fun u => bsRotation4 (d.theta u))
      ((d.r x/(2*x)) • BS4.kBS4 * bsRotation4 (d.theta x)) x := by
    simpa only [Function.comp_def, Matrix.smul_mul] using hb0
  have hd := (uv_freeFrame_hasDerivAt d x).mul hb
  have hu : (d.freeFrame x).transpose * d.freeFrame x = 1 :=
    freeRotation4_orthogonal (x-d.xStar)
  have he : (-omega4 * d.freeFrame x) * bsRotation4 (d.theta x) +
      d.freeFrame x * ((d.r x/(2*x)) • BS4.kBS4 * bsRotation4 (d.theta x)) =
      d.rawGenerator x * d.rawFrame x - d.rawFrame x * (d.KoscRot x+d.KremRot x) := by
    unfold UVKernelData.rawGenerator UVKernelData.rawFrame
    have hg :
        (-omega4 + d.freeFrame x * d.Gtilde x * (d.freeFrame x).transpose) *
          (d.freeFrame x * bsRotation4 (d.theta x)) =
        -omega4 * d.freeFrame x * bsRotation4 (d.theta x) +
          d.freeFrame x * d.Gtilde x * bsRotation4 (d.theta x) := by
      rw [Matrix.add_mul]
      simp only [mul_assoc]
      rw [← mul_assoc (d.freeFrame x).transpose, hu, one_mul]
    rw [hg]
    rw [mul_assoc (d.freeFrame x) (bsRotation4 (d.theta x)), uv_rotation_kernel_cancellation]
    rw [h.decomposition x hx.le]
    noncomm_ring
  change HasDerivAt (d.freeFrame * (fun u => bsRotation4 (d.theta u))) _ x
  rw [he] at hd
  exact hd

/-- The reconstructed raw generator is the original one whenever Gtilde is
formed by the manuscript interaction-picture definition. This is not an ODE premise. -/
theorem uv_rawGenerator_eq_of_interaction_definition (d : UVKernelData) (x : ℝ) (G : Mat4)
    (hdef : d.Gtilde x = (d.freeFrame x).transpose * (G + omega4) * d.freeFrame x) :
    d.rawGenerator x = G := by
  have hu : d.freeFrame x * (d.freeFrame x).transpose = 1 :=
    mul_eq_one_comm.mp (freeRotation4_orthogonal (x-d.xStar))
  unfold UVKernelData.rawGenerator
  rw [hdef]
  have he : d.freeFrame x * ((d.freeFrame x).transpose * (G+omega4) * d.freeFrame x) *
      (d.freeFrame x).transpose = G+omega4 := by
    calc
      _ = (d.freeFrame x * (d.freeFrame x).transpose) * (G+omega4) *
          (d.freeFrame x * (d.freeFrame x).transpose) := by noncomm_ring
      _ = _ := by rw [hu]; simp
  rw [he]; abel

/-- Physical-frame ODE for the same supplied dressed solution. In applications
F is the canonical construction, whose derivative and bounds are already proved. -/
theorem uv_restoredFundamental_hasDerivAt {d : UVKernelData} {F : ℝ → Mat4} {xMin cK x : ℝ}
    (h : UVHypotheses d xMin cK)
    (hc : ContinuousOn (fun u => d.r u / u) (Ioi xMin)) (hx : xMin < x)
    (hF : HasDerivAt F ((d.KoscRot x+d.KremRot x)*F x) x) :
    HasDerivAt (restoredFundamental d.rawFrame F)
      (d.rawGenerator x * restoredFundamental d.rawFrame F x) x :=
  restoredFundamental_hasDerivAt (U := d.rawFrame) (F := F) (G := d.rawGenerator)
    (K := fun u => d.KoscRot u+d.KremRot u) (uv_rawFrame_hasDerivAt h hc hx) hF

end Inflation

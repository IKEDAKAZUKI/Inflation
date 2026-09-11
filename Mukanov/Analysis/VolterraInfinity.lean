import Mathlib.Analysis.CStarAlgebra.Matrix

namespace Mukanov

open Filter Topology
open scoped Matrix.Norms.L2Operator

def IsNormalizedAtInfinity {n : Type*} [Fintype n] [DecidableEq n]
    (F : ℝ → Matrix n n ℝ) : Prop :=
  Tendsto F atTop (𝓝 1)

theorem normalizedAtInfinity_of_norm_sub_tendsto_zero
    {n : Type*} [Fintype n] [DecidableEq n]
    {F : ℝ → Matrix n n ℝ}
    (h : Tendsto (fun x => ‖F x - 1‖) atTop (𝓝 0)) :
    IsNormalizedAtInfinity F := by
  exact (tendsto_iff_norm_sub_tendsto_zero).2 h

theorem tendsto_mul_fixed_of_normalized
    {n : Type*} [Fintype n] [DecidableEq n]
    {F : ℝ → Matrix n n ℝ} {A B : Matrix n n ℝ}
    (hF : IsNormalizedAtInfinity F) :
    Tendsto (fun x => A * F x * B) atTop (𝓝 (A * B)) := by
  have hA : Tendsto (fun _ : ℝ => A) atTop (𝓝 A) := tendsto_const_nhds
  have hB : Tendsto (fun _ : ℝ => B) atTop (𝓝 B) := tendsto_const_nhds
  simpa [IsNormalizedAtInfinity] using (hA.mul hF).mul hB

structure VolterraTailData where
  tail : ℝ → ℝ
  tailNonneg : ∀ x, 0 ≤ tail x
  tailTendsZero : Tendsto tail atTop (𝓝 0)

end Mukanov

import Inflation.Modulation.InvariantRegularity

/-! Observation rows, their matrix embeddings, and scale invariance of the
normalized Gram amplitude. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Modulation
open Features Filter Topology Set
open scoped Matrix.Norms.L2Operator

def matrixFromRow (L : Row4) : Mat4 := fun i j => if i=q then L j else 0

def dualRow (L : Row4) (W : ℝ → Mat4) (t : ℝ) : Row4 :=
  observeRow (matrixFromRow L*(W t)⁻¹)

theorem observe_matrixFromRow (L : Row4) : observeRow (matrixFromRow L)=L := by
  funext j
  simp [observeRow,matrixFromRow]

theorem rowInvariant_scale_all (w : Row4) (c : ℝ) (hc : c ≠ 0) :
    rowInvariant (c • w)=rowInvariant w := by
  by_cases hw : w=0
  · simp [hw,rowInvariant,envelopeAmplitude,amplitudeRadicand,rowTotal,rowSq,rowDot,
      systemRow,environmentRow]
  · exact rowInvariant_scale w hw c hc

end Inflation.Modulation

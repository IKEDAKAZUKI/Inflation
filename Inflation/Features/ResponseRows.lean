import Inflation.Features.QuadraticKick
import Inflation.Features.Envelope
import Inflation.Ultraviolet.BeamSplitter

/-! The envelope is attached to the physical observation row e_q^T W.
The fixed final-side free and beam-splitter rotations are retained in W. -/
noncomputable section
set_option autoImplicit false
namespace Inflation.Features

def curvatureRow (W : Mat4) : Row := fun i => W q (0,i)
def entropyRow (W : Mat4) : Row := fun i => W q (1,i)

/-- Leading preparation-side beam-splitter rotation from the raw normalized flow. -/
def leadingResponse (W : Mat4) (theta : ℝ) : Mat4 :=
  W*BS4.toMat4 (BS4.rotation (-theta))

theorem physical_row_mixing (W : Mat4) (theta : ℝ) :
    curvatureRow (leadingResponse W theta)=mixedS (curvatureRow W) (entropyRow W) theta ∧
    entropyRow (leadingResponse W theta)=mixedE (curvatureRow W) (entropyRow W) theta := by
  constructor <;> ext i <;> fin_cases i <;>
    simp [curvatureRow,entropyRow,leadingResponse,mixedS,mixedE,BS4.toMat4,
      BS4.modeMatrix,BS4.rotation,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two] <;> ring

/-- Symplecticity makes the original curvature observation row nonzero. -/
theorem physical_row_total_pos (W : Mat4) (hW : IsPaperSymplectic W) :
    0<rowTotal (curvatureRow W) (entropyRow W) := by
  have h0 := rowSq_nonneg (curvatureRow W)
  have h1 := rowSq_nonneg (entropyRow W)
  by_contra! hbad
  have hz : W q (0,0)=0 ∧ W q (0,1)=0 ∧ W q (1,0)=0 ∧ W q (1,1)=0 := by
    dsimp [rowTotal,rowSq,rowDot,curvatureRow,entropyRow] at hbad h0 h1
    exact ⟨by nlinarith [sq_nonneg (W q (0,0)),sq_nonneg (W q (0,1)),
        sq_nonneg (W q (1,0)),sq_nonneg (W q (1,1))],
      by nlinarith [sq_nonneg (W q (0,0)),sq_nonneg (W q (0,1)),
        sq_nonneg (W q (1,0)),sq_nonneg (W q (1,1))],
      by nlinarith [sq_nonneg (W q (0,0)),sq_nonneg (W q (0,1)),
        sq_nonneg (W q (1,0)),sq_nonneg (W q (1,1))],
      by nlinarith [sq_nonneg (W q (0,0)),sq_nonneg (W q (0,1)),
        sq_nonneg (W q (1,0)),sq_nonneg (W q (1,1))]⟩
  have h := congrFun (congrFun hW q) p
  simp [Matrix.mul_apply,Matrix.transpose_apply,Fintype.sum_prod_type,
    Fin.sum_univ_two,hz.1,hz.2.1,hz.2.2.1,hz.2.2.2,omega4,Mat2.omega] at h

/-- Equation (70) computed from one exact leading response equals the intrinsic amplitude. -/
theorem physical_amplitude_single_phase (W : Mat4) (theta : ℝ) :
    envelopeAmplitude (curvatureRow (leadingResponse W theta))
      (entropyRow (leadingResponse W theta))=
        envelopeAmplitude (curvatureRow W) (entropyRow W) := by
  rw [(physical_row_mixing W theta).1,(physical_row_mixing W theta).2]
  exact equation70 _ _ _

/-- Final-side rotations are included before the physical curvature row is selected. -/
theorem physical_final_frame (U0 UBS F : Mat4) (theta : ℝ) :
    curvatureRow (leadingResponse (U0*UBS*F) theta)=
      mixedS (curvatureRow (U0*UBS*F)) (entropyRow (U0*UBS*F)) theta :=
  (physical_row_mixing _ _).1

/-- Common free rotations preserve both the dot product and the amplitude formula. -/
def rotateRow (u : Row) (phi : ℝ) : Row :=
  ![u 0*Real.cos phi+u 1*Real.sin phi,-u 0*Real.sin phi+u 1*Real.cos phi]

theorem common_free_rotation_invariants (u v : Row) (phi : ℝ) :
    rowSq (rotateRow u phi)=rowSq u ∧
      rowSq (rotateRow v phi)=rowSq v ∧
      rowDot (rotateRow u phi) (rotateRow v phi)=rowDot u v := by
  have h := Real.sin_sq_add_cos_sq phi
  have hs (a b : Row) : rowDot (rotateRow a phi) (rotateRow b phi)=rowDot a b := by
    have hab := congrArg (fun z : ℝ => rowDot a b*z) h
    dsimp [rowDot,rotateRow]
    dsimp [rowDot] at hab
    nlinarith [hab]
  exact ⟨hs u u,hs v v,hs u v⟩

theorem common_free_rotation_amplitude (u v : Row) (phi : ℝ) :
    envelopeAmplitude (rotateRow u phi) (rotateRow v phi)=envelopeAmplitude u v := by
  obtain ⟨hu,hv,hc⟩ := common_free_rotation_invariants u v phi
  simp only [envelopeAmplitude,amplitudeRadicand,rowTotal,hu,hv,hc]

end Inflation.Features

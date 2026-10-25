import Inflation.Features.ResponseRows
import Inflation.Ultraviolet.Rotations

/-! Appendix E, E1-E2. The invariant belongs to the same physical four-component
row and agrees with twice the preceding feature-envelope amplitude. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Modulation
open Features

abbrev Row4 := Phase → ℝ

def systemRow (w : Row4) : Row := fun i => w (0,i)
def environmentRow (w : Row4) : Row := fun i => w (1,i)
def rowMass (w : Row4) : ℝ := rowTotal (systemRow w) (environmentRow w)
def rowDet (w : Row4) : ℝ := rowArea (systemRow w) (environmentRow w)
def rowInvariant (w : Row4) : ℝ := 2*envelopeAmplitude (systemRow w) (environmentRow w)
def observeRow (S : Mat4) : Row4 := fun j => S q j

theorem rowMass_coordinates (w : Row4) :
    rowMass w=(w (0,0))^2+(w (0,1))^2+(w (1,0))^2+(w (1,1))^2 := by
  simp [rowMass,rowTotal,rowSq,rowDot,systemRow,environmentRow,pow_two]
  ring

theorem rowMass_pos (w : Row4) (hw : w ≠ 0) : 0<rowMass w := by
  rw [rowMass_coordinates]
  by_contra! h
  have hz : w (0,0)=0 ∧ w (0,1)=0 ∧ w (1,0)=0 ∧ w (1,1)=0 :=
    ⟨by nlinarith [sq_nonneg (w (0,0)),sq_nonneg (w (0,1)),sq_nonneg (w (1,0)),sq_nonneg (w (1,1))],
     by nlinarith [sq_nonneg (w (0,0)),sq_nonneg (w (0,1)),sq_nonneg (w (1,0)),sq_nonneg (w (1,1))],
     by nlinarith [sq_nonneg (w (0,0)),sq_nonneg (w (0,1)),sq_nonneg (w (1,0)),sq_nonneg (w (1,1))],
     by nlinarith [sq_nonneg (w (0,0)),sq_nonneg (w (0,1)),sq_nonneg (w (1,0)),sq_nonneg (w (1,1))]⟩
  apply hw
  funext ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> simp_all

theorem rowInvariant_nonneg (w : Row4) : 0≤rowInvariant w := by
  have hd : 0≤rowTotal (systemRow w) (environmentRow w) :=
    add_nonneg (rowSq_nonneg _) (rowSq_nonneg _)
  exact mul_nonneg (by norm_num) (div_nonneg (Real.sqrt_nonneg _) hd)

theorem rowInvariant_bounds (w : Row4) (hw : w ≠ 0) :
    0≤rowInvariant w ∧ rowInvariant w≤1 := by
  have h := amplitude_bounds (systemRow w) (environmentRow w) (rowMass_pos w hw)
  unfold rowInvariant
  constructor <;> linarith [h.1,h.2]

/-- E2, with the actual four coordinates. -/
theorem rowInvariant_gram (w : Row4) (hw : w ≠ 0) :
    (rowInvariant w)^2=1-4*(rowDet w)^2/(rowMass w)^2 :=
  relative_amplitude_gram _ _ (rowMass_pos w hw)

/-- E1 in the manuscript's square-root normalization. -/
theorem rowInvariant_formula (w : Row4) :
    rowInvariant w=Real.sqrt
      ((rowSq (systemRow w)-rowSq (environmentRow w))^2+
        4*(rowDot (systemRow w) (environmentRow w))^2)/rowMass w := by
  have he : (rowSq (systemRow w)-rowSq (environmentRow w))^2+
      4*(rowDot (systemRow w) (environmentRow w))^2=
      4*amplitudeRadicand (systemRow w) (environmentRow w) := by unfold amplitudeRadicand; ring
  rw [he,Real.sqrt_mul (by norm_num : (0 : ℝ)≤4)]
  norm_num [rowInvariant,envelopeAmplitude,rowMass]
  ring

theorem rowMass_scale (w : Row4) (c : ℝ) : rowMass (c • w)=c^2*rowMass w := by
  simp [rowMass_coordinates,Pi.smul_apply,smul_eq_mul]
  ring

theorem rowDet_scale (w : Row4) (c : ℝ) : rowDet (c • w)=c^2*rowDet w := by
  simp [rowDet,rowArea,systemRow,environmentRow,Pi.smul_apply,smul_eq_mul]
  ring

theorem rowInvariant_scale (w : Row4) (hw : w ≠ 0) (c : ℝ) (hc : c ≠ 0) :
    rowInvariant (c • w)=rowInvariant w := by
  have hcw : c • w ≠ 0 := smul_ne_zero hc hw
  apply (sq_eq_sq₀ (rowInvariant_nonneg _) (rowInvariant_nonneg _)).mp
  rw [rowInvariant_gram _ hcw,rowInvariant_gram _ hw,rowMass_scale,rowDet_scale]
  field_simp

/-- Continuity includes physical rows with zero modulation amplitude. -/
theorem rowInvariant_continuousAt (w : Row4) (hw : w ≠ 0) :
    ContinuousAt rowInvariant w := by
  have hp : Continuous (fun w : Row4 => amplitudeRadicand (systemRow w) (environmentRow w)) := by
    unfold amplitudeRadicand rowSq rowDot systemRow environmentRow
    fun_prop
  have hd : Continuous rowMass := by
    unfold rowMass rowTotal rowSq rowDot systemRow environmentRow
    fun_prop
  exact continuousAt_const.mul ((Real.continuous_sqrt.comp hp).continuousAt.div hd.continuousAt
    (rowMass_pos w hw).ne')

/-- The same leading beam-splitter action as in the feature-response module. -/
theorem rowInvariant_beamSplitter (S : Mat4) (theta : ℝ) :
    rowInvariant (observeRow (S*bsRotation4 (-theta)))=rowInvariant (observeRow S) := by
  exact congrArg (fun z : ℝ => 2*z) (physical_amplitude_single_phase S theta)

theorem observed_row_ne_zero (S : Mat4) (hS : IsPaperSymplectic S) : observeRow S ≠ 0 := by
  intro hz
  have h := physical_row_total_pos S hS
  change 0<rowMass (observeRow S) at h
  rw [hz] at h
  norm_num [rowMass,rowTotal,rowSq,rowDot,systemRow,environmentRow] at h

end Inflation.Modulation

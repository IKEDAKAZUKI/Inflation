import Inflation.Modulation.LateProjection
import Inflation.Modulation.LateLyapunov
import Inflation.Modulation.PhysicalRegularity

/-! The exact center/stable coordinates of the physical late system.
The real time s=-log x makes its remaining perturbation exponentially integrable. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Modulation
open Features
open scoped Matrix.Norms.L2Operator

def lateCoordinates (r m : ℝ) (z : Row4) : Row4 :=
  packRow (z (0,0)+m^2/(3*physicalMassSq r m)*z (0,1)-
    3*r/physicalMassSq r m*z (1,0)-r/physicalMassSq r m*z (1,1))
    (z (0,1)) (z (1,0)-r/physicalMassSq r m*z (0,1))
    (z (1,1)+3*r/physicalMassSq r m*z (0,1))

def inverseLateCoordinates (r m : ℝ) (y : Row4) : Row4 :=
  packRow (y (0,0)-m^2/(3*physicalMassSq r m)*y (0,1)+
    3*r/physicalMassSq r m*y (1,0)+r/physicalMassSq r m*y (1,1))
    (y (0,1)) (y (1,0)+r/physicalMassSq r m*y (0,1))
    (y (1,1)-3*r/physicalMassSq r m*y (0,1))

def lateCoordinatesLinear (r m : ℝ) : Row4 →ₗ[ℝ] Row4 where
  toFun := lateCoordinates r m
  map_add' u v := by
    funext ⟨i,j⟩
    fin_cases i <;> fin_cases j <;> simp [lateCoordinates,packRow] <;> ring
  map_smul' c v := by
    funext ⟨i,j⟩
    fin_cases i <;> fin_cases j <;> simp [lateCoordinates,packRow] <;> ring

def inverseLateCoordinatesLinear (r m : ℝ) : Row4 →ₗ[ℝ] Row4 where
  toFun := inverseLateCoordinates r m
  map_add' u v := by
    funext ⟨i,j⟩
    fin_cases i <;> fin_cases j <;> simp [inverseLateCoordinates,packRow] <;> ring
  map_smul' c v := by
    funext ⟨i,j⟩
    fin_cases i <;> fin_cases j <;> simp [inverseLateCoordinates,packRow] <;> ring

theorem lateCoordinates_inverse (r m : ℝ) (y : Row4) :
    lateCoordinates r m (inverseLateCoordinates r m y)=y := by
  funext ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> dsimp [lateCoordinates,inverseLateCoordinates,packRow] <;> ring

theorem inverseLateCoordinates_inverse (r m : ℝ) (z : Row4) :
    inverseLateCoordinates r m (lateCoordinates r m z)=z := by
  funext ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> dsimp [lateCoordinates,inverseLateCoordinates,packRow] <;> ring

theorem lateCoordinates_decouples_residue (r m : ℝ) (hr : r ≠ 0) (z : Row4) :
    lateCoordinates r m ((-lateResidue r m).mulVec z)=
      lateDecoupledAction (physicalMassSq r m) (lateCoordinates r m z) := by
  have hM : physicalMassSq r m ≠ 0 := (physicalMassSq_pos r m hr).ne'
  funext ⟨i,j⟩
  fin_cases i <;> fin_cases j <;>
    simp [lateCoordinates,lateDecoupledAction,lateResidue,phaseIndex,packRow,
      Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Fin.sum_univ_two]
  all_goals field_simp [hM]
  all_goals simp only [physicalMassSq]
  all_goals ring

def latePerturbationAction (r m : ℝ) (y : Row4) : Row4 :=
  lateCoordinates r m ((-latePerturbation).mulVec (inverseLateCoordinates r m y))

theorem latePerturbationAction_continuous (r m : ℝ) : Continuous (latePerturbationAction r m) := by
  unfold latePerturbationAction lateCoordinates inverseLateCoordinates packRow
  fun_prop

theorem latePerturbationAction_smul (r m c : ℝ) (y : Row4) :
    latePerturbationAction r m (c • y)=c • latePerturbationAction r m y := by
  funext ⟨i,j⟩
  fin_cases i <;> fin_cases j <;>
    simp [latePerturbationAction,lateCoordinates,inverseLateCoordinates,latePerturbation,
      phaseIndex,packRow,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Fin.sum_univ_two] <;> ring

/-- Exact transformed equation for every classical solution of the original residue system. -/
theorem lateCoordinates_hasDerivAt (r m : ℝ) (hr : r ≠ 0) (z : ℝ → Row4)
    (s : ℝ) (hz : HasDerivAt z
      ((-lateResidue r m).mulVec (z s)+Real.exp (-2*s) • ((-latePerturbation).mulVec (z s))) s) :
    HasDerivAt (fun t => lateCoordinates r m (z t))
      (lateDecoupledAction (physicalMassSq r m) (lateCoordinates r m (z s))+
        Real.exp (-2*s) • latePerturbationAction r m (lateCoordinates r m (z s))) s := by
  let L := (lateCoordinatesLinear r m).toContinuousLinearMap
  have hd := L.hasFDerivAt.comp_hasDerivAt s hz
  change HasDerivAt (fun t => lateCoordinates r m (z t))
    (lateCoordinates r m ((-lateResidue r m).mulVec (z s)+
      Real.exp (-2*s) • ((-latePerturbation).mulVec (z s)))) s at hd
  have he : lateCoordinates r m ((-lateResidue r m).mulVec (z s)+
      Real.exp (-2*s) • ((-latePerturbation).mulVec (z s)))=
      lateDecoupledAction (physicalMassSq r m) (lateCoordinates r m (z s))+
        Real.exp (-2*s) • latePerturbationAction r m (lateCoordinates r m (z s)) := by
    change (lateCoordinatesLinear r m) (_+_)=_
    rw [map_add,map_smul]
    change lateCoordinates r m ((-lateResidue r m).mulVec (z s))+
      Real.exp (-2*s) • lateCoordinates r m ((-latePerturbation).mulVec (z s))=_
    rw [lateCoordinates_decouples_residue r m hr]
    simp only [latePerturbationAction,inverseLateCoordinates_inverse]
  rw [he] at hd
  exact hd

end Inflation.Modulation

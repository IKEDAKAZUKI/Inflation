import Inflation.Modulation.PreparationLimit
import Inflation.Modulation.AdjointReduction
import Inflation.MukhanovSasaki.UVHypotheses
import Inflation.Ultraviolet.GlobalStateChannel
import Inflation.Ultraviolet.Propagator

/-! The first clause of the new Theorem 2 for the actual constant-turn MS
family. Its normalized global W is constructed from r and m, with every
local integrability and Hamiltonian condition discharged. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Modulation
open MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator

def physicalUVData (r m : ℝ) : UVKernelData := msUVData r (physicalMassSq r m) 1 1

theorem physical_generator_continuousOn (r m : ℝ) :
    ContinuousOn (fun x => msGenerator x r (physicalMassSq r m)) (Ioi (0 : ℝ)) := by
  intro x hx
  have hx0 : x ≠ 0 := ne_of_gt hx
  have hInv : ContinuousAt (fun t : ℝ => 1/t) x := continuousAt_const.div continuousAt_id (ne_of_gt hx)
  have hr : ContinuousAt (fun t : ℝ => r/t) x := continuousAt_const.div continuousAt_id (ne_of_gt hx)
  have hM : ContinuousAt (fun t : ℝ => physicalMassSq r m/t^2) x :=
    continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero _ (ne_of_gt hx))
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_pi.2
  rintro ⟨i,j⟩
  apply continuousAt_pi.2
  rintro ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    dsimp [msGenerator,fromBlocks,Mat2.ofEntries]
  all_goals try simp only [neg_div]
  all_goals fun_prop (disch := assumption)

theorem physical_generator_hamiltonian (r m x : ℝ) :
    (msGenerator x r (physicalMassSq r m)).transpose*omega4+
      omega4*msGenerator x r (physicalMassSq r m)=0 := by
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [msGenerator,fromBlocks,Mat2.ofEntries,omega4,Mat2.omega,
      Matrix.mul_apply,Matrix.transpose_apply,Fintype.sum_prod_type,Fin.sum_univ_two] <;> ring

/-- The same global solution used to define the physical response, on x>0. -/
def NormalizedPhysicalFlow (r m : ℝ) (W : ℝ → Mat4) : Prop :=
  LocallyACMatrixOnIoi W 0 ∧
  (∀ᵐ x,0<x → HasDerivAt W (msGenerator x r (physicalMassSq r m)*W x) x) ∧
  (∀ x>0,IsPaperSymplectic (W x)) ∧
  Tendsto (fun x => ((physicalUVData r m).rawFrame x)⁻¹*W x) atTop (𝓝 (1 : Mat4))

/-- Construction from the model parameters, prior to any late-mode or
Legendre connection assumption. -/
theorem normalized_physical_flow_exists (r m : ℝ) (hr : r ≠ 0) :
    ∃ W : ℝ → Mat4,NormalizedPhysicalFlow r m W := by
  have hUV : UVHypotheses (physicalUVData r m) 1 (msMultiplierConstant r (physicalMassSq r m) 1) :=
    msUV_hypotheses hr (by norm_num) (by norm_num)
  have he (x : ℝ) : (physicalUVData r m).rawGenerator x=msGenerator x r (physicalMassSq r m) :=
    msUVData_rawGenerator _ _ _ _ _
  have hfun : (physicalUVData r m).rawGenerator=(fun x => msGenerator x r (physicalMassSq r m)) := funext he
  have hloc : LocallyIntegrableOn (physicalUVData r m).rawGenerator (Ioi (0 : ℝ)) volume := by
    rw [hfun]
    exact (physical_generator_continuousOn r m).locallyIntegrableOn (μ := volume) measurableSet_Ioi
  have hham : ∀ᵐ x,0<x → ((physicalUVData r m).rawGenerator x).transpose*omega4+
      omega4*(physicalUVData r m).rawGenerator x=0 :=
    Eventually.of_forall (fun x _ => by rw [he]; exact physical_generator_hamiltonian r m x)
  obtain ⟨W,hAC,hODE,hSym,hNorm,_⟩ := uv_L1_global_state_channel hUV hloc hham
  exact ⟨W,hAC,by simpa only [he] using hODE,hSym,hNorm⟩

/-- Completed first assertion of the new Theorem 2. The preparation limit
exists at every positive fixed observation scale of the actual MS family. -/
theorem physical_preparation_limit_exists (r m : ℝ) (hr : r ≠ 0) :
    ∃ W : ℝ → Mat4,NormalizedPhysicalFlow r m W ∧
      ∀ ell>0,Tendsto (relativeResponse W ell) atTop (𝓝 (rowInvariant (observeRow (W ell)))) := by
  obtain ⟨W,hW⟩ := normalized_physical_flow_exists r m hr
  exact ⟨W,hW,fun ell hell => preparation_limit (physicalUVData r m) W hW.2.2.1 hW.2.2.2 ell hell⟩

theorem physical_preparation_limit (r m : ℝ) {W : ℝ → Mat4}
    (hW : NormalizedPhysicalFlow r m W) (ell : ℝ) (hell : 0<ell) :
    Tendsto (relativeResponse W ell) atTop (𝓝 (rowInvariant (observeRow (W ell)))) :=
  preparation_limit (physicalUVData r m) W hW.2.2.1 hW.2.2.2 ell hell

/-- Identification with the independent original raw initial-value problem. -/
theorem physical_propagator_boundary (r m : ℝ) {W : ℝ → Mat4}
    (hW : NormalizedPhysicalFlow r m W) :
    RawPropagatorBoundary (fun x => msGenerator x r (physicalMassSq r m)) (fundamentalFlow W) :=
  general_raw_flow_boundary hW.1 hW.2.1 hW.2.2.1

theorem physical_propagator_unique (r m : ℝ) {W : ℝ → Mat4}
    (hW : NormalizedPhysicalFlow r m W) (S : ℝ → ℝ → Mat4)
    (hS : RawPropagatorBoundary (fun x => msGenerator x r (physicalMassSq r m)) S) :
    ∀ x>0,∀ t>0,S x t=fundamentalFlow W x t :=
  general_raw_flow_unique hW.1 hW.2.1 hW.2.2.1
    (Eventually.of_forall (fun x _ => physical_generator_hamiltonian r m x)) hS

end Inflation.Modulation

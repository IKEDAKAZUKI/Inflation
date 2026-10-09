import Inflation.MukhanovSasaki.HilbertEvolution

/-! Original system/environment block Weyl law for every constructed Sp(4)
unitary, and the actual arbitrary-input replacement channel. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open FockTraceClass

theorem original_system_weyl_tensor (xi : WeylSpace) :
    jointWeyl (systemWeylDirection xi)=fockTensorOperator (weyl xi) 1 := by
  rw [joint_system_weyl]
  simp only [jointDisplacement,displacement_zero,weyl]
  rfl

theorem original_system_block_pullback (S : JointPhaseMatrix) (xi : WeylSpace) :
    jointWeyl (jointWeylPullback S (systemWeylDirection xi))=
      fockTensorOperator (weyl (weylPullback (systemBlock S) xi))
        (weyl (weylPullback (environmentBlock S) xi)) := by
  rw [joint_weyl_mode_pair]
  have h0 : modeWeylDirection (jointWeylPullback S (systemWeylDirection xi)) 0=
      weylPullback (systemBlock S) xi := by
    ext j
    fin_cases j <;> simp [modeWeylDirection,jointWeylPullback,systemWeylDirection,weylPullback,
      systemBlock,Fintype.sum_prod_type,Fin.sum_univ_two,mul_comm]
  have h1 : modeWeylDirection (jointWeylPullback S (systemWeylDirection xi)) 1=
      weylPullback (environmentBlock S) xi := by
    ext j
    fin_cases j <;> simp [modeWeylDirection,jointWeylPullback,systemWeylDirection,weylPullback,
      environmentBlock,Fintype.sum_prod_type,Fin.sum_univ_two,mul_comm]
  rw [h0,h1]

theorem original_implemented_block_weyl (U : JointFockUnitary) (S : JointPhaseMatrix)
    (hU : ImplementsJoint U S) (xi : WeylSpace) :
    U.toLinearIsometry.toContinuousLinearMap.adjoint.comp
      ((fockTensorOperator (weyl xi) 1).comp U.toLinearIsometry.toContinuousLinearMap)=
        fockTensorOperator (weyl (weylPullback (systemBlock S) xi))
          (weyl (weylPullback (environmentBlock S) xi)) := by
  rw [← original_system_weyl_tensor,joint_implemented_adjoint_weyl U S hU,
    original_system_block_pullback]

theorem original_implemented_replacement_weyl (U : JointFockUnitary) (S : JointPhaseMatrix)
    (hU : ImplementsJoint U S) (rho : FockDensity (ℕ × ℕ))
    (T : FockTraceClass ℕ) (xi : WeylSpace) :
    actualWeylCharacteristic
      ((retainedDilation U (ofDensity rho) ⟨rho.positive,rho.trace_one⟩).map T) xi=
      actualWeylCharacteristic T (weylPullback (systemBlock S) xi)*
        actualWeylCharacteristic (retainedEnvironment (ofDensity rho))
          (weylPullback (environmentBlock S) xi) :=
  retained_dilation_weyl_law U (ofDensity rho) ⟨rho.positive,rho.trace_one⟩ _ _
    (original_implemented_block_weyl U S hU) T xi

/-- The same original MS two-time flow and retained entropy marginal, for every
complex trace-class curvature input. No Gaussian input condition is imposed. -/
theorem ms_replacement_original_weyl {r m2 xStar ell : ℝ}
    (hr : r ≠ 0) (he : 0 < ell) (hs : ell ≤ xStar)
    (x t : MSTailScale r ell) (T : FockTraceClass ℕ) (xi : WeylSpace) :
    let S := fundamentalFlow (msCanonicalW (m2 := m2) hr he hs) x.val t.val
    actualWeylCharacteristic ((msReplacementChannel (m2 := m2) hr he hs x t).map T) xi=
      actualWeylCharacteristic T (weylPullback (systemBlock S) xi)*
        actualWeylCharacteristic (ofDensity (msRetainedEntropyDensity (m2 := m2) hr he hs t))
          (weylPullback (environmentBlock S) xi) :=
  original_implemented_replacement_weyl _ _ (ms_hilbert_propagator_implements hr he hs x t)
    (msBDReference (m2 := m2) hr he hs t) T xi

end Inflation.Bosonic

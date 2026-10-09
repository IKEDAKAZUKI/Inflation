import Mukanov.Bosonic.PreparedKrausPurification

/-! Exact column normalization of the constructed reduced purification. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace Mukanov.Bosonic
open Filter Topology InnerProductSpace
open FockTraceClass

theorem prepared_kraus_column_square_sum {ι ε κ : Type}
    (U : FockSpace (ι × ε) ≃ₗᵢ[ℂ] FockSpace (ι × ε))
    (sigma : FockTraceClass ε) (hsigma : IsDensity sigma) (x : FockSpace (ι × κ)) :
    HasSum (fun p => ‖preparedKrausColumn U sigma x p‖^2) (‖x‖^2) := by
  have hs := prepared_kraus_column_square_summable U sigma hsigma x
  have hf := hs.hasSum.prod_fiberwise
    (fun a => fock_slice_square_sum (preparedJointVector U x (environmentColumn sigma a)))
  have hr : HasSum (fun a => ‖preparedJointVector U x (environmentColumn sigma a)‖^2) (‖x‖^2) := by
    simpa only [prepared_joint_vector_norm, mul_pow, mul_one] using
      (environment_column_weights sigma hsigma).mul_left (‖x‖^2)
  rw [← hf.unique hr]
  exact hs.hasSum

end Mukanov.Bosonic

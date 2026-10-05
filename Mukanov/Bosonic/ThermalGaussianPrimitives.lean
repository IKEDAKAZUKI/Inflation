import Mukanov.Bosonic.GaussianWeylAction
import Mukanov.Bosonic.LossAmplifierParameters

/-! Actual loss and amplifier characteristic laws in the original full matrix convention. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mukanov.Bosonic
open FockTraceClass

theorem pure_loss_actual_gaussian_law (eta : ℝ) (h0 : 0 ≤ eta) (h1 : eta ≤ 1) :
    ActualGaussianWeylLaw (pureLossFockChannel eta h0 h1)
      (Real.sqrt eta • (1 : OnePhaseMatrix)) (((1-eta)/2) • (1 : OnePhaseMatrix)) := by
  intro T xi
  change fockTrace ((pureLossLocal eta h0 h1 T).val * weyl xi) = _
  rw [pure_loss_weyl_trace_formula,one_covariance_form_scalar,one_pullback_scalar]
  congr 2
  push_cast
  ring

def gainAmplifier (G : ℝ) (hG : 1 ≤ G) : FockChannel ℕ ℕ :=
  vacuumAmplifier (gainSqueezingParameter G)
    (gain_squeezing_parameter_range G hG).1 (gain_squeezing_parameter_range G hG).2

theorem gain_amplifier_actual_gaussian_law (G : ℝ) (hG : 1 ≤ G) :
    ActualGaussianWeylLaw (gainAmplifier G hG)
      (Real.sqrt G • (1 : OnePhaseMatrix)) (((G-1)/2) • (1 : OnePhaseMatrix)) := by
  intro T xi
  change fockTrace (((vacuumAmplifier (gainSqueezingParameter G) _ _).map T).val * weyl xi) = _
  rw [vacuum_amplifier_weyl_law,gain_squeezing_noise G hG,gain_squeezing_scale G hG,
    one_covariance_form_scalar,one_pullback_scalar]
  congr 2
  push_cast
  ring

end Mukanov.Bosonic

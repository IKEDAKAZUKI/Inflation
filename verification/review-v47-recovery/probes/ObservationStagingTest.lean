import Mukanov.Bosonic.ObservationLiteralConstants

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 100000000
namespace Mukanov.Bosonic

def stagedObservationFirst : ObservationWindow :=
  ⟨⟨473,by decide⟩,⟨(-3:ℚ),(-95/32:ℚ)⟩,.before⟩

theorem staged_observation_first_valid : stagedObservationFirst.Valid := by
  unfold ObservationWindow.Valid
  dsimp only [stagedObservationFirst]
  unfold correlationRange correlationPolynomial referencePolynomial
  unfold responseRange signedResponsePolynomial responsePolynomial
  rw [← initialInverseLiteral_eq_original,← replacementInverseLiteral_eq_original]
  decide +kernel

end Mukanov.Bosonic

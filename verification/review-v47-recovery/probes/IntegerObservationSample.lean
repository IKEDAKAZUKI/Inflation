import Mukanov.Bosonic.IntegerObservationWindows

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 100000000
namespace Mukanov.Bosonic

def firstIntegerObservationWindow : ObservationWindow :=
  ⟨⟨473,by decide⟩,⟨(-3:ℚ),(-95/32:ℚ)⟩,.before⟩

theorem first_integer_observation_valid :
    IntegerObservation.Valid firstIntegerObservationWindow := by decide +kernel

end Mukanov.Bosonic

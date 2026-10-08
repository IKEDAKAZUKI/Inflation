import Mukanov.Bosonic.IntegerObservationWindows
import Mukanov.FiniteTurn.ObservationInteger.Batch04

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 100000000
namespace Mukanov.Bosonic

def integerObservationWindow0060 : ObservationWindow :=
  ⟨⟨531,by decide⟩,⟨(9/16:ℚ),(5/8:ℚ)⟩,.between⟩
theorem integer_observation_window_0060_valid : IntegerObservation.Valid integerObservationWindow0060 := by decide +kernel

def integerObservationWindow0061 : ObservationWindow :=
  ⟨⟨532,by decide⟩,⟨(5/8:ℚ),(11/16:ℚ)⟩,.between⟩
theorem integer_observation_window_0061_valid : IntegerObservation.Valid integerObservationWindow0061 := by decide +kernel

def integerObservationWindow0062 : ObservationWindow :=
  ⟨⟨533,by decide⟩,⟨(11/16:ℚ),(3/4:ℚ)⟩,.between⟩
theorem integer_observation_window_0062_valid : IntegerObservation.Valid integerObservationWindow0062 := by decide +kernel

def integerObservationWindow0063 : ObservationWindow :=
  ⟨⟨534,by decide⟩,⟨(3/4:ℚ),(13/16:ℚ)⟩,.between⟩
theorem integer_observation_window_0063_valid : IntegerObservation.Valid integerObservationWindow0063 := by decide +kernel

def integerObservationWindow0064 : ObservationWindow :=
  ⟨⟨535,by decide⟩,⟨(13/16:ℚ),(7/8:ℚ)⟩,.between⟩
theorem integer_observation_window_0064_valid : IntegerObservation.Valid integerObservationWindow0064 := by decide +kernel

def integerObservationWindow0065 : ObservationWindow :=
  ⟨⟨536,by decide⟩,⟨(7/8:ℚ),(15/16:ℚ)⟩,.between⟩
theorem integer_observation_window_0065_valid : IntegerObservation.Valid integerObservationWindow0065 := by decide +kernel

def integerObservationWindowsBatch10 : List ObservationWindow := [integerObservationWindow0060,integerObservationWindow0061,integerObservationWindow0062,integerObservationWindow0063,integerObservationWindow0064,integerObservationWindow0065]
theorem integer_observation_windows_batch10_valid : ∀ w ∈ integerObservationWindowsBatch10,IntegerObservation.Valid w := by
  intro w hw
  simp only [integerObservationWindowsBatch10,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact integer_observation_window_0060_valid
  · exact integer_observation_window_0061_valid
  · exact integer_observation_window_0062_valid
  · exact integer_observation_window_0063_valid
  · exact integer_observation_window_0064_valid
  · exact integer_observation_window_0065_valid

theorem integer_observation_windows_batch10_chain :
    ObservationChain (9/16:ℚ) (15/16:ℚ) integerObservationWindowsBatch10 := by decide +kernel

end Mukanov.Bosonic

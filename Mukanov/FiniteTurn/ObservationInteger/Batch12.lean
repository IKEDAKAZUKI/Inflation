import Mukanov.Bosonic.IntegerObservationWindows
import Mukanov.FiniteTurn.ObservationInteger.Batch06

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 100000000
namespace Mukanov.Bosonic

def integerObservationWindow0072 : ObservationWindow :=
  ⟨⟨541,by decide⟩,⟨(19/16:ℚ),(5/4:ℚ)⟩,.after⟩
theorem integer_observation_window_0072_valid : IntegerObservation.Valid integerObservationWindow0072 := by decide +kernel

def integerObservationWindow0073 : ObservationWindow :=
  ⟨⟨542,by decide⟩,⟨(5/4:ℚ),(21/16:ℚ)⟩,.after⟩
theorem integer_observation_window_0073_valid : IntegerObservation.Valid integerObservationWindow0073 := by decide +kernel

def integerObservationWindow0074 : ObservationWindow :=
  ⟨⟨543,by decide⟩,⟨(21/16:ℚ),(11/8:ℚ)⟩,.after⟩
theorem integer_observation_window_0074_valid : IntegerObservation.Valid integerObservationWindow0074 := by decide +kernel

def integerObservationWindow0075 : ObservationWindow :=
  ⟨⟨544,by decide⟩,⟨(11/8:ℚ),(23/16:ℚ)⟩,.after⟩
theorem integer_observation_window_0075_valid : IntegerObservation.Valid integerObservationWindow0075 := by decide +kernel

def integerObservationWindow0076 : ObservationWindow :=
  ⟨⟨545,by decide⟩,⟨(23/16:ℚ),(3/2:ℚ)⟩,.after⟩
theorem integer_observation_window_0076_valid : IntegerObservation.Valid integerObservationWindow0076 := by decide +kernel

def integerObservationWindow0077 : ObservationWindow :=
  ⟨⟨546,by decide⟩,⟨(3/2:ℚ),(25/16:ℚ)⟩,.after⟩
theorem integer_observation_window_0077_valid : IntegerObservation.Valid integerObservationWindow0077 := by decide +kernel

def integerObservationWindowsBatch12 : List ObservationWindow := [integerObservationWindow0072,integerObservationWindow0073,integerObservationWindow0074,integerObservationWindow0075,integerObservationWindow0076,integerObservationWindow0077]
theorem integer_observation_windows_batch12_valid : ∀ w ∈ integerObservationWindowsBatch12,IntegerObservation.Valid w := by
  intro w hw
  simp only [integerObservationWindowsBatch12,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact integer_observation_window_0072_valid
  · exact integer_observation_window_0073_valid
  · exact integer_observation_window_0074_valid
  · exact integer_observation_window_0075_valid
  · exact integer_observation_window_0076_valid
  · exact integer_observation_window_0077_valid

theorem integer_observation_windows_batch12_chain :
    ObservationChain (19/16:ℚ) (25/16:ℚ) integerObservationWindowsBatch12 := by decide +kernel

end Mukanov.Bosonic

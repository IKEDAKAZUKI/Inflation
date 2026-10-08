import Mukanov.Bosonic.IntegerObservationWindows
import Mukanov.FiniteTurn.ObservationInteger.Batch00

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 100000000
namespace Mukanov.Bosonic

def integerObservationWindow0036 : ObservationWindow :=
  ⟨⟨509,by decide⟩,⟨(-13/16:ℚ),(-3/4:ℚ)⟩,.before⟩
theorem integer_observation_window_0036_valid : IntegerObservation.Valid integerObservationWindow0036 := by decide +kernel

def integerObservationWindow0037 : ObservationWindow :=
  ⟨⟨510,by decide⟩,⟨(-3/4:ℚ),(-11/16:ℚ)⟩,.before⟩
theorem integer_observation_window_0037_valid : IntegerObservation.Valid integerObservationWindow0037 := by decide +kernel

def integerObservationWindow0038 : ObservationWindow :=
  ⟨⟨511,by decide⟩,⟨(-11/16:ℚ),(-5/8:ℚ)⟩,.before⟩
theorem integer_observation_window_0038_valid : IntegerObservation.Valid integerObservationWindow0038 := by decide +kernel

def integerObservationWindow0039 : ObservationWindow :=
  ⟨⟨512,by decide⟩,⟨(-5/8:ℚ),(-9/16:ℚ)⟩,.before⟩
theorem integer_observation_window_0039_valid : IntegerObservation.Valid integerObservationWindow0039 := by decide +kernel

def integerObservationWindow0040 : ObservationWindow :=
  ⟨⟨513,by decide⟩,⟨(-9/16:ℚ),(-1/2:ℚ)⟩,.before⟩
theorem integer_observation_window_0040_valid : IntegerObservation.Valid integerObservationWindow0040 := by decide +kernel

def integerObservationWindow0041 : ObservationWindow :=
  ⟨⟨514,by decide⟩,⟨(-1/2:ℚ),(-7/16:ℚ)⟩,.before⟩
theorem integer_observation_window_0041_valid : IntegerObservation.Valid integerObservationWindow0041 := by decide +kernel

def integerObservationWindowsBatch06 : List ObservationWindow := [integerObservationWindow0036,integerObservationWindow0037,integerObservationWindow0038,integerObservationWindow0039,integerObservationWindow0040,integerObservationWindow0041]
theorem integer_observation_windows_batch06_valid : ∀ w ∈ integerObservationWindowsBatch06,IntegerObservation.Valid w := by
  intro w hw
  simp only [integerObservationWindowsBatch06,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact integer_observation_window_0036_valid
  · exact integer_observation_window_0037_valid
  · exact integer_observation_window_0038_valid
  · exact integer_observation_window_0039_valid
  · exact integer_observation_window_0040_valid
  · exact integer_observation_window_0041_valid

theorem integer_observation_windows_batch06_chain :
    ObservationChain (-13/16:ℚ) (-7/16:ℚ) integerObservationWindowsBatch06 := by decide +kernel

end Mukanov.Bosonic

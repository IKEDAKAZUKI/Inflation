import Mukanov.Bosonic.IntegerObservationWindows
import Mukanov.FiniteTurn.ObservationInteger.Batch17

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 100000000
namespace Mukanov.Bosonic

def integerObservationWindow0138 : ObservationWindow :=
  ⟨⟨607,by decide⟩,⟨(85/16:ℚ),(43/8:ℚ)⟩,.after⟩
theorem integer_observation_window_0138_valid : IntegerObservation.Valid integerObservationWindow0138 := by decide +kernel

def integerObservationWindow0139 : ObservationWindow :=
  ⟨⟨608,by decide⟩,⟨(43/8:ℚ),(87/16:ℚ)⟩,.after⟩
theorem integer_observation_window_0139_valid : IntegerObservation.Valid integerObservationWindow0139 := by decide +kernel

def integerObservationWindow0140 : ObservationWindow :=
  ⟨⟨609,by decide⟩,⟨(87/16:ℚ),(11/2:ℚ)⟩,.after⟩
theorem integer_observation_window_0140_valid : IntegerObservation.Valid integerObservationWindow0140 := by decide +kernel

def integerObservationWindow0141 : ObservationWindow :=
  ⟨⟨610,by decide⟩,⟨(11/2:ℚ),(89/16:ℚ)⟩,.after⟩
theorem integer_observation_window_0141_valid : IntegerObservation.Valid integerObservationWindow0141 := by decide +kernel

def integerObservationWindow0142 : ObservationWindow :=
  ⟨⟨611,by decide⟩,⟨(89/16:ℚ),(45/8:ℚ)⟩,.after⟩
theorem integer_observation_window_0142_valid : IntegerObservation.Valid integerObservationWindow0142 := by decide +kernel

def integerObservationWindow0143 : ObservationWindow :=
  ⟨⟨612,by decide⟩,⟨(45/8:ℚ),(91/16:ℚ)⟩,.after⟩
theorem integer_observation_window_0143_valid : IntegerObservation.Valid integerObservationWindow0143 := by decide +kernel

def integerObservationWindowsBatch23 : List ObservationWindow := [integerObservationWindow0138,integerObservationWindow0139,integerObservationWindow0140,integerObservationWindow0141,integerObservationWindow0142,integerObservationWindow0143]
theorem integer_observation_windows_batch23_valid : ∀ w ∈ integerObservationWindowsBatch23,IntegerObservation.Valid w := by
  intro w hw
  simp only [integerObservationWindowsBatch23,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact integer_observation_window_0138_valid
  · exact integer_observation_window_0139_valid
  · exact integer_observation_window_0140_valid
  · exact integer_observation_window_0141_valid
  · exact integer_observation_window_0142_valid
  · exact integer_observation_window_0143_valid

theorem integer_observation_windows_batch23_chain :
    ObservationChain (85/16:ℚ) (91/16:ℚ) integerObservationWindowsBatch23 := by decide +kernel

end Mukanov.Bosonic

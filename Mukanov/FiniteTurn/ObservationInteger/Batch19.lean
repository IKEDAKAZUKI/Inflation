import Mukanov.Bosonic.IntegerObservationWindows
import Mukanov.FiniteTurn.ObservationInteger.Batch13

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 100000000
namespace Mukanov.Bosonic

def integerObservationWindow0114 : ObservationWindow :=
  ⟨⟨583,by decide⟩,⟨(61/16:ℚ),(31/8:ℚ)⟩,.after⟩
theorem integer_observation_window_0114_valid : IntegerObservation.Valid integerObservationWindow0114 := by decide +kernel

def integerObservationWindow0115 : ObservationWindow :=
  ⟨⟨584,by decide⟩,⟨(31/8:ℚ),(63/16:ℚ)⟩,.after⟩
theorem integer_observation_window_0115_valid : IntegerObservation.Valid integerObservationWindow0115 := by decide +kernel

def integerObservationWindow0116 : ObservationWindow :=
  ⟨⟨585,by decide⟩,⟨(63/16:ℚ),(4/1:ℚ)⟩,.after⟩
theorem integer_observation_window_0116_valid : IntegerObservation.Valid integerObservationWindow0116 := by decide +kernel

def integerObservationWindow0117 : ObservationWindow :=
  ⟨⟨586,by decide⟩,⟨(4/1:ℚ),(65/16:ℚ)⟩,.after⟩
theorem integer_observation_window_0117_valid : IntegerObservation.Valid integerObservationWindow0117 := by decide +kernel

def integerObservationWindow0118 : ObservationWindow :=
  ⟨⟨587,by decide⟩,⟨(65/16:ℚ),(33/8:ℚ)⟩,.after⟩
theorem integer_observation_window_0118_valid : IntegerObservation.Valid integerObservationWindow0118 := by decide +kernel

def integerObservationWindow0119 : ObservationWindow :=
  ⟨⟨588,by decide⟩,⟨(33/8:ℚ),(67/16:ℚ)⟩,.after⟩
theorem integer_observation_window_0119_valid : IntegerObservation.Valid integerObservationWindow0119 := by decide +kernel

def integerObservationWindowsBatch19 : List ObservationWindow := [integerObservationWindow0114,integerObservationWindow0115,integerObservationWindow0116,integerObservationWindow0117,integerObservationWindow0118,integerObservationWindow0119]
theorem integer_observation_windows_batch19_valid : ∀ w ∈ integerObservationWindowsBatch19,IntegerObservation.Valid w := by
  intro w hw
  simp only [integerObservationWindowsBatch19,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact integer_observation_window_0114_valid
  · exact integer_observation_window_0115_valid
  · exact integer_observation_window_0116_valid
  · exact integer_observation_window_0117_valid
  · exact integer_observation_window_0118_valid
  · exact integer_observation_window_0119_valid

theorem integer_observation_windows_batch19_chain :
    ObservationChain (61/16:ℚ) (67/16:ℚ) integerObservationWindowsBatch19 := by decide +kernel

end Mukanov.Bosonic

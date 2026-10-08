import Mukanov.Bosonic.IntegerObservationWindows
import Mukanov.FiniteTurn.ObservationInteger.Batch07

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 100000000
namespace Mukanov.Bosonic

def integerObservationWindow0078 : ObservationWindow :=
  ⟨⟨547,by decide⟩,⟨(25/16:ℚ),(13/8:ℚ)⟩,.after⟩
theorem integer_observation_window_0078_valid : IntegerObservation.Valid integerObservationWindow0078 := by decide +kernel

def integerObservationWindow0079 : ObservationWindow :=
  ⟨⟨548,by decide⟩,⟨(13/8:ℚ),(27/16:ℚ)⟩,.after⟩
theorem integer_observation_window_0079_valid : IntegerObservation.Valid integerObservationWindow0079 := by decide +kernel

def integerObservationWindow0080 : ObservationWindow :=
  ⟨⟨549,by decide⟩,⟨(27/16:ℚ),(7/4:ℚ)⟩,.after⟩
theorem integer_observation_window_0080_valid : IntegerObservation.Valid integerObservationWindow0080 := by decide +kernel

def integerObservationWindow0081 : ObservationWindow :=
  ⟨⟨550,by decide⟩,⟨(7/4:ℚ),(29/16:ℚ)⟩,.after⟩
theorem integer_observation_window_0081_valid : IntegerObservation.Valid integerObservationWindow0081 := by decide +kernel

def integerObservationWindow0082 : ObservationWindow :=
  ⟨⟨551,by decide⟩,⟨(29/16:ℚ),(15/8:ℚ)⟩,.after⟩
theorem integer_observation_window_0082_valid : IntegerObservation.Valid integerObservationWindow0082 := by decide +kernel

def integerObservationWindow0083 : ObservationWindow :=
  ⟨⟨552,by decide⟩,⟨(15/8:ℚ),(31/16:ℚ)⟩,.after⟩
theorem integer_observation_window_0083_valid : IntegerObservation.Valid integerObservationWindow0083 := by decide +kernel

def integerObservationWindowsBatch13 : List ObservationWindow := [integerObservationWindow0078,integerObservationWindow0079,integerObservationWindow0080,integerObservationWindow0081,integerObservationWindow0082,integerObservationWindow0083]
theorem integer_observation_windows_batch13_valid : ∀ w ∈ integerObservationWindowsBatch13,IntegerObservation.Valid w := by
  intro w hw
  simp only [integerObservationWindowsBatch13,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact integer_observation_window_0078_valid
  · exact integer_observation_window_0079_valid
  · exact integer_observation_window_0080_valid
  · exact integer_observation_window_0081_valid
  · exact integer_observation_window_0082_valid
  · exact integer_observation_window_0083_valid

theorem integer_observation_windows_batch13_chain :
    ObservationChain (25/16:ℚ) (31/16:ℚ) integerObservationWindowsBatch13 := by decide +kernel

end Mukanov.Bosonic

import Mukanov.Bosonic.IntegerObservationWindows
import Mukanov.FiniteTurn.ObservationInteger.Batch11

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 100000000
namespace Mukanov.Bosonic

def integerObservationWindow0102 : ObservationWindow :=
  ⟨⟨571,by decide⟩,⟨(49/16:ℚ),(25/8:ℚ)⟩,.after⟩
theorem integer_observation_window_0102_valid : IntegerObservation.Valid integerObservationWindow0102 := by decide +kernel

def integerObservationWindow0103 : ObservationWindow :=
  ⟨⟨572,by decide⟩,⟨(25/8:ℚ),(51/16:ℚ)⟩,.after⟩
theorem integer_observation_window_0103_valid : IntegerObservation.Valid integerObservationWindow0103 := by decide +kernel

def integerObservationWindow0104 : ObservationWindow :=
  ⟨⟨573,by decide⟩,⟨(51/16:ℚ),(13/4:ℚ)⟩,.after⟩
theorem integer_observation_window_0104_valid : IntegerObservation.Valid integerObservationWindow0104 := by decide +kernel

def integerObservationWindow0105 : ObservationWindow :=
  ⟨⟨574,by decide⟩,⟨(13/4:ℚ),(53/16:ℚ)⟩,.after⟩
theorem integer_observation_window_0105_valid : IntegerObservation.Valid integerObservationWindow0105 := by decide +kernel

def integerObservationWindow0106 : ObservationWindow :=
  ⟨⟨575,by decide⟩,⟨(53/16:ℚ),(27/8:ℚ)⟩,.after⟩
theorem integer_observation_window_0106_valid : IntegerObservation.Valid integerObservationWindow0106 := by decide +kernel

def integerObservationWindow0107 : ObservationWindow :=
  ⟨⟨576,by decide⟩,⟨(27/8:ℚ),(55/16:ℚ)⟩,.after⟩
theorem integer_observation_window_0107_valid : IntegerObservation.Valid integerObservationWindow0107 := by decide +kernel

def integerObservationWindowsBatch17 : List ObservationWindow := [integerObservationWindow0102,integerObservationWindow0103,integerObservationWindow0104,integerObservationWindow0105,integerObservationWindow0106,integerObservationWindow0107]
theorem integer_observation_windows_batch17_valid : ∀ w ∈ integerObservationWindowsBatch17,IntegerObservation.Valid w := by
  intro w hw
  simp only [integerObservationWindowsBatch17,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact integer_observation_window_0102_valid
  · exact integer_observation_window_0103_valid
  · exact integer_observation_window_0104_valid
  · exact integer_observation_window_0105_valid
  · exact integer_observation_window_0106_valid
  · exact integer_observation_window_0107_valid

theorem integer_observation_windows_batch17_chain :
    ObservationChain (49/16:ℚ) (55/16:ℚ) integerObservationWindowsBatch17 := by decide +kernel

end Mukanov.Bosonic

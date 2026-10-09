import Mukanov.Bosonic.IntegerObservationWindows
import Mukanov.FiniteTurn.ObservationInteger.Batch10

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 100000000
namespace Mukanov.Bosonic

def integerObservationWindow0096 : ObservationWindow :=
  ⟨⟨565,by decide⟩,⟨(43/16:ℚ),(11/4:ℚ)⟩,.after⟩
theorem integer_observation_window_0096_valid : IntegerObservation.Valid integerObservationWindow0096 := by decide +kernel

def integerObservationWindow0097 : ObservationWindow :=
  ⟨⟨566,by decide⟩,⟨(11/4:ℚ),(45/16:ℚ)⟩,.after⟩
theorem integer_observation_window_0097_valid : IntegerObservation.Valid integerObservationWindow0097 := by decide +kernel

def integerObservationWindow0098 : ObservationWindow :=
  ⟨⟨567,by decide⟩,⟨(45/16:ℚ),(23/8:ℚ)⟩,.after⟩
theorem integer_observation_window_0098_valid : IntegerObservation.Valid integerObservationWindow0098 := by decide +kernel

def integerObservationWindow0099 : ObservationWindow :=
  ⟨⟨568,by decide⟩,⟨(23/8:ℚ),(47/16:ℚ)⟩,.after⟩
theorem integer_observation_window_0099_valid : IntegerObservation.Valid integerObservationWindow0099 := by decide +kernel

def integerObservationWindow0100 : ObservationWindow :=
  ⟨⟨569,by decide⟩,⟨(47/16:ℚ),(3/1:ℚ)⟩,.after⟩
theorem integer_observation_window_0100_valid : IntegerObservation.Valid integerObservationWindow0100 := by decide +kernel

def integerObservationWindow0101 : ObservationWindow :=
  ⟨⟨570,by decide⟩,⟨(3/1:ℚ),(49/16:ℚ)⟩,.after⟩
theorem integer_observation_window_0101_valid : IntegerObservation.Valid integerObservationWindow0101 := by decide +kernel

def integerObservationWindowsBatch16 : List ObservationWindow := [integerObservationWindow0096,integerObservationWindow0097,integerObservationWindow0098,integerObservationWindow0099,integerObservationWindow0100,integerObservationWindow0101]
theorem integer_observation_windows_batch16_valid : ∀ w ∈ integerObservationWindowsBatch16,IntegerObservation.Valid w := by
  intro w hw
  simp only [integerObservationWindowsBatch16,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact integer_observation_window_0096_valid
  · exact integer_observation_window_0097_valid
  · exact integer_observation_window_0098_valid
  · exact integer_observation_window_0099_valid
  · exact integer_observation_window_0100_valid
  · exact integer_observation_window_0101_valid

theorem integer_observation_windows_batch16_chain :
    ObservationChain (43/16:ℚ) (49/16:ℚ) integerObservationWindowsBatch16 := by decide +kernel

end Mukanov.Bosonic

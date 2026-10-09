import Mukanov.Bosonic.IntegerObservationWindows
import Mukanov.FiniteTurn.ObservationInteger.Batch09

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 100000000
namespace Mukanov.Bosonic

def integerObservationWindow0090 : ObservationWindow :=
  ⟨⟨559,by decide⟩,⟨(37/16:ℚ),(19/8:ℚ)⟩,.after⟩
theorem integer_observation_window_0090_valid : IntegerObservation.Valid integerObservationWindow0090 := by decide +kernel

def integerObservationWindow0091 : ObservationWindow :=
  ⟨⟨560,by decide⟩,⟨(19/8:ℚ),(39/16:ℚ)⟩,.after⟩
theorem integer_observation_window_0091_valid : IntegerObservation.Valid integerObservationWindow0091 := by decide +kernel

def integerObservationWindow0092 : ObservationWindow :=
  ⟨⟨561,by decide⟩,⟨(39/16:ℚ),(5/2:ℚ)⟩,.after⟩
theorem integer_observation_window_0092_valid : IntegerObservation.Valid integerObservationWindow0092 := by decide +kernel

def integerObservationWindow0093 : ObservationWindow :=
  ⟨⟨562,by decide⟩,⟨(5/2:ℚ),(41/16:ℚ)⟩,.after⟩
theorem integer_observation_window_0093_valid : IntegerObservation.Valid integerObservationWindow0093 := by decide +kernel

def integerObservationWindow0094 : ObservationWindow :=
  ⟨⟨563,by decide⟩,⟨(41/16:ℚ),(21/8:ℚ)⟩,.after⟩
theorem integer_observation_window_0094_valid : IntegerObservation.Valid integerObservationWindow0094 := by decide +kernel

def integerObservationWindow0095 : ObservationWindow :=
  ⟨⟨564,by decide⟩,⟨(21/8:ℚ),(43/16:ℚ)⟩,.after⟩
theorem integer_observation_window_0095_valid : IntegerObservation.Valid integerObservationWindow0095 := by decide +kernel

def integerObservationWindowsBatch15 : List ObservationWindow := [integerObservationWindow0090,integerObservationWindow0091,integerObservationWindow0092,integerObservationWindow0093,integerObservationWindow0094,integerObservationWindow0095]
theorem integer_observation_windows_batch15_valid : ∀ w ∈ integerObservationWindowsBatch15,IntegerObservation.Valid w := by
  intro w hw
  simp only [integerObservationWindowsBatch15,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact integer_observation_window_0090_valid
  · exact integer_observation_window_0091_valid
  · exact integer_observation_window_0092_valid
  · exact integer_observation_window_0093_valid
  · exact integer_observation_window_0094_valid
  · exact integer_observation_window_0095_valid

theorem integer_observation_windows_batch15_chain :
    ObservationChain (37/16:ℚ) (43/16:ℚ) integerObservationWindowsBatch15 := by decide +kernel

end Mukanov.Bosonic

import Mukanov.Bosonic.IntegerObservationWindows
import Mukanov.FiniteTurn.ObservationInteger.Batch18

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 100000000
namespace Mukanov.Bosonic

def integerObservationWindow0144 : ObservationWindow :=
  ⟨⟨613,by decide⟩,⟨(91/16:ℚ),(23/4:ℚ)⟩,.after⟩
theorem integer_observation_window_0144_valid : IntegerObservation.Valid integerObservationWindow0144 := by decide +kernel

def integerObservationWindow0145 : ObservationWindow :=
  ⟨⟨614,by decide⟩,⟨(23/4:ℚ),(93/16:ℚ)⟩,.after⟩
theorem integer_observation_window_0145_valid : IntegerObservation.Valid integerObservationWindow0145 := by decide +kernel

def integerObservationWindow0146 : ObservationWindow :=
  ⟨⟨615,by decide⟩,⟨(93/16:ℚ),(47/8:ℚ)⟩,.after⟩
theorem integer_observation_window_0146_valid : IntegerObservation.Valid integerObservationWindow0146 := by decide +kernel

def integerObservationWindow0147 : ObservationWindow :=
  ⟨⟨616,by decide⟩,⟨(47/8:ℚ),(95/16:ℚ)⟩,.after⟩
theorem integer_observation_window_0147_valid : IntegerObservation.Valid integerObservationWindow0147 := by decide +kernel

def integerObservationWindow0148 : ObservationWindow :=
  ⟨⟨617,by decide⟩,⟨(95/16:ℚ),(6/1:ℚ)⟩,.after⟩
theorem integer_observation_window_0148_valid : IntegerObservation.Valid integerObservationWindow0148 := by decide +kernel

def integerObservationWindowsBatch24 : List ObservationWindow := [integerObservationWindow0144,integerObservationWindow0145,integerObservationWindow0146,integerObservationWindow0147,integerObservationWindow0148]
theorem integer_observation_windows_batch24_valid : ∀ w ∈ integerObservationWindowsBatch24,IntegerObservation.Valid w := by
  intro w hw
  simp only [integerObservationWindowsBatch24,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · exact integer_observation_window_0144_valid
  · exact integer_observation_window_0145_valid
  · exact integer_observation_window_0146_valid
  · exact integer_observation_window_0147_valid
  · exact integer_observation_window_0148_valid

theorem integer_observation_windows_batch24_chain :
    ObservationChain (91/16:ℚ) (6/1:ℚ) integerObservationWindowsBatch24 := by decide +kernel

end Mukanov.Bosonic

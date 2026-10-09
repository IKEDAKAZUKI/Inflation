import Mukanov.Bosonic.IntegerObservationWindows
import Mukanov.FiniteTurn.ObservationInteger.Batch16

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 100000000
namespace Mukanov.Bosonic

def integerObservationWindow0132 : ObservationWindow :=
  ⟨⟨601,by decide⟩,⟨(79/16:ℚ),(5/1:ℚ)⟩,.after⟩
theorem integer_observation_window_0132_valid : IntegerObservation.Valid integerObservationWindow0132 := by decide +kernel

def integerObservationWindow0133 : ObservationWindow :=
  ⟨⟨602,by decide⟩,⟨(5/1:ℚ),(81/16:ℚ)⟩,.after⟩
theorem integer_observation_window_0133_valid : IntegerObservation.Valid integerObservationWindow0133 := by decide +kernel

def integerObservationWindow0134 : ObservationWindow :=
  ⟨⟨603,by decide⟩,⟨(81/16:ℚ),(41/8:ℚ)⟩,.after⟩
theorem integer_observation_window_0134_valid : IntegerObservation.Valid integerObservationWindow0134 := by decide +kernel

def integerObservationWindow0135 : ObservationWindow :=
  ⟨⟨604,by decide⟩,⟨(41/8:ℚ),(83/16:ℚ)⟩,.after⟩
theorem integer_observation_window_0135_valid : IntegerObservation.Valid integerObservationWindow0135 := by decide +kernel

def integerObservationWindow0136 : ObservationWindow :=
  ⟨⟨605,by decide⟩,⟨(83/16:ℚ),(21/4:ℚ)⟩,.after⟩
theorem integer_observation_window_0136_valid : IntegerObservation.Valid integerObservationWindow0136 := by decide +kernel

def integerObservationWindow0137 : ObservationWindow :=
  ⟨⟨606,by decide⟩,⟨(21/4:ℚ),(85/16:ℚ)⟩,.after⟩
theorem integer_observation_window_0137_valid : IntegerObservation.Valid integerObservationWindow0137 := by decide +kernel

def integerObservationWindowsBatch22 : List ObservationWindow := [integerObservationWindow0132,integerObservationWindow0133,integerObservationWindow0134,integerObservationWindow0135,integerObservationWindow0136,integerObservationWindow0137]
theorem integer_observation_windows_batch22_valid : ∀ w ∈ integerObservationWindowsBatch22,IntegerObservation.Valid w := by
  intro w hw
  simp only [integerObservationWindowsBatch22,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact integer_observation_window_0132_valid
  · exact integer_observation_window_0133_valid
  · exact integer_observation_window_0134_valid
  · exact integer_observation_window_0135_valid
  · exact integer_observation_window_0136_valid
  · exact integer_observation_window_0137_valid

theorem integer_observation_windows_batch22_chain :
    ObservationChain (79/16:ℚ) (85/16:ℚ) integerObservationWindowsBatch22 := by decide +kernel

end Mukanov.Bosonic

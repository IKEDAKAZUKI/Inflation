import Mukanov.Bosonic.IntegerObservationWindows
import Mukanov.FiniteTurn.ObservationInteger.Batch12

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 100000000
namespace Mukanov.Bosonic

def integerObservationWindow0108 : ObservationWindow :=
  ⟨⟨577,by decide⟩,⟨(55/16:ℚ),(7/2:ℚ)⟩,.after⟩
theorem integer_observation_window_0108_valid : IntegerObservation.Valid integerObservationWindow0108 := by decide +kernel

def integerObservationWindow0109 : ObservationWindow :=
  ⟨⟨578,by decide⟩,⟨(7/2:ℚ),(57/16:ℚ)⟩,.after⟩
theorem integer_observation_window_0109_valid : IntegerObservation.Valid integerObservationWindow0109 := by decide +kernel

def integerObservationWindow0110 : ObservationWindow :=
  ⟨⟨579,by decide⟩,⟨(57/16:ℚ),(29/8:ℚ)⟩,.after⟩
theorem integer_observation_window_0110_valid : IntegerObservation.Valid integerObservationWindow0110 := by decide +kernel

def integerObservationWindow0111 : ObservationWindow :=
  ⟨⟨580,by decide⟩,⟨(29/8:ℚ),(59/16:ℚ)⟩,.after⟩
theorem integer_observation_window_0111_valid : IntegerObservation.Valid integerObservationWindow0111 := by decide +kernel

def integerObservationWindow0112 : ObservationWindow :=
  ⟨⟨581,by decide⟩,⟨(59/16:ℚ),(15/4:ℚ)⟩,.after⟩
theorem integer_observation_window_0112_valid : IntegerObservation.Valid integerObservationWindow0112 := by decide +kernel

def integerObservationWindow0113 : ObservationWindow :=
  ⟨⟨582,by decide⟩,⟨(15/4:ℚ),(61/16:ℚ)⟩,.after⟩
theorem integer_observation_window_0113_valid : IntegerObservation.Valid integerObservationWindow0113 := by decide +kernel

def integerObservationWindowsBatch18 : List ObservationWindow := [integerObservationWindow0108,integerObservationWindow0109,integerObservationWindow0110,integerObservationWindow0111,integerObservationWindow0112,integerObservationWindow0113]
theorem integer_observation_windows_batch18_valid : ∀ w ∈ integerObservationWindowsBatch18,IntegerObservation.Valid w := by
  intro w hw
  simp only [integerObservationWindowsBatch18,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact integer_observation_window_0108_valid
  · exact integer_observation_window_0109_valid
  · exact integer_observation_window_0110_valid
  · exact integer_observation_window_0111_valid
  · exact integer_observation_window_0112_valid
  · exact integer_observation_window_0113_valid

theorem integer_observation_windows_batch18_chain :
    ObservationChain (55/16:ℚ) (61/16:ℚ) integerObservationWindowsBatch18 := by decide +kernel

end Mukanov.Bosonic

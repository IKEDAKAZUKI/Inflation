import Mukanov.Bosonic.IntegerObservationWindows
import Mukanov.FiniteTurn.ObservationInteger.Batch08

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 100000000
namespace Mukanov.Bosonic

def integerObservationWindow0084 : ObservationWindow :=
  ⟨⟨553,by decide⟩,⟨(31/16:ℚ),(2/1:ℚ)⟩,.after⟩
theorem integer_observation_window_0084_valid : IntegerObservation.Valid integerObservationWindow0084 := by decide +kernel

def integerObservationWindow0085 : ObservationWindow :=
  ⟨⟨554,by decide⟩,⟨(2/1:ℚ),(33/16:ℚ)⟩,.after⟩
theorem integer_observation_window_0085_valid : IntegerObservation.Valid integerObservationWindow0085 := by decide +kernel

def integerObservationWindow0086 : ObservationWindow :=
  ⟨⟨555,by decide⟩,⟨(33/16:ℚ),(17/8:ℚ)⟩,.after⟩
theorem integer_observation_window_0086_valid : IntegerObservation.Valid integerObservationWindow0086 := by decide +kernel

def integerObservationWindow0087 : ObservationWindow :=
  ⟨⟨556,by decide⟩,⟨(17/8:ℚ),(35/16:ℚ)⟩,.after⟩
theorem integer_observation_window_0087_valid : IntegerObservation.Valid integerObservationWindow0087 := by decide +kernel

def integerObservationWindow0088 : ObservationWindow :=
  ⟨⟨557,by decide⟩,⟨(35/16:ℚ),(9/4:ℚ)⟩,.after⟩
theorem integer_observation_window_0088_valid : IntegerObservation.Valid integerObservationWindow0088 := by decide +kernel

def integerObservationWindow0089 : ObservationWindow :=
  ⟨⟨558,by decide⟩,⟨(9/4:ℚ),(37/16:ℚ)⟩,.after⟩
theorem integer_observation_window_0089_valid : IntegerObservation.Valid integerObservationWindow0089 := by decide +kernel

def integerObservationWindowsBatch14 : List ObservationWindow := [integerObservationWindow0084,integerObservationWindow0085,integerObservationWindow0086,integerObservationWindow0087,integerObservationWindow0088,integerObservationWindow0089]
theorem integer_observation_windows_batch14_valid : ∀ w ∈ integerObservationWindowsBatch14,IntegerObservation.Valid w := by
  intro w hw
  simp only [integerObservationWindowsBatch14,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact integer_observation_window_0084_valid
  · exact integer_observation_window_0085_valid
  · exact integer_observation_window_0086_valid
  · exact integer_observation_window_0087_valid
  · exact integer_observation_window_0088_valid
  · exact integer_observation_window_0089_valid

theorem integer_observation_windows_batch14_chain :
    ObservationChain (31/16:ℚ) (37/16:ℚ) integerObservationWindowsBatch14 := by decide +kernel

end Mukanov.Bosonic

import Mukanov.Bosonic.IntegerObservationWindows
import Mukanov.FiniteTurn.ObservationInteger.Batch05

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 100000000
namespace Mukanov.Bosonic

def integerObservationWindow0066 : ObservationWindow :=
  ⟨⟨537,by decide⟩,⟨(15/16:ℚ),(4075/4096:ℚ)⟩,.between⟩
theorem integer_observation_window_0066_valid : IntegerObservation.Valid integerObservationWindow0066 := by decide +kernel

def integerObservationWindow0067 : ObservationWindow :=
  ⟨⟨537,by decide⟩,⟨(4075/4096:ℚ),(1019/1024:ℚ)⟩,.secondRoot⟩
theorem integer_observation_window_0067_valid : IntegerObservation.Valid integerObservationWindow0067 := by decide +kernel

def integerObservationWindow0068 : ObservationWindow :=
  ⟨⟨537,by decide⟩,⟨(1019/1024:ℚ),(1/1:ℚ)⟩,.after⟩
theorem integer_observation_window_0068_valid : IntegerObservation.Valid integerObservationWindow0068 := by decide +kernel

def integerObservationWindow0069 : ObservationWindow :=
  ⟨⟨538,by decide⟩,⟨(1/1:ℚ),(17/16:ℚ)⟩,.after⟩
theorem integer_observation_window_0069_valid : IntegerObservation.Valid integerObservationWindow0069 := by decide +kernel

def integerObservationWindow0070 : ObservationWindow :=
  ⟨⟨539,by decide⟩,⟨(17/16:ℚ),(9/8:ℚ)⟩,.after⟩
theorem integer_observation_window_0070_valid : IntegerObservation.Valid integerObservationWindow0070 := by decide +kernel

def integerObservationWindow0071 : ObservationWindow :=
  ⟨⟨540,by decide⟩,⟨(9/8:ℚ),(19/16:ℚ)⟩,.after⟩
theorem integer_observation_window_0071_valid : IntegerObservation.Valid integerObservationWindow0071 := by decide +kernel

def integerObservationWindowsBatch11 : List ObservationWindow := [integerObservationWindow0066,integerObservationWindow0067,integerObservationWindow0068,integerObservationWindow0069,integerObservationWindow0070,integerObservationWindow0071]
theorem integer_observation_windows_batch11_valid : ∀ w ∈ integerObservationWindowsBatch11,IntegerObservation.Valid w := by
  intro w hw
  simp only [integerObservationWindowsBatch11,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact integer_observation_window_0066_valid
  · exact integer_observation_window_0067_valid
  · exact integer_observation_window_0068_valid
  · exact integer_observation_window_0069_valid
  · exact integer_observation_window_0070_valid
  · exact integer_observation_window_0071_valid

theorem integer_observation_windows_batch11_chain :
    ObservationChain (15/16:ℚ) (19/16:ℚ) integerObservationWindowsBatch11 := by decide +kernel

end Mukanov.Bosonic

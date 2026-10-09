import Mukanov.Bosonic.IntegerObservationWindows

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 100000000
namespace Mukanov.Bosonic

def integerObservationWindow0030 : ObservationWindow :=
  ⟨⟨503,by decide⟩,⟨(-19/16:ℚ),(-9/8:ℚ)⟩,.before⟩
theorem integer_observation_window_0030_valid : IntegerObservation.Valid integerObservationWindow0030 := by decide +kernel

def integerObservationWindow0031 : ObservationWindow :=
  ⟨⟨504,by decide⟩,⟨(-9/8:ℚ),(-17/16:ℚ)⟩,.before⟩
theorem integer_observation_window_0031_valid : IntegerObservation.Valid integerObservationWindow0031 := by decide +kernel

def integerObservationWindow0032 : ObservationWindow :=
  ⟨⟨505,by decide⟩,⟨(-17/16:ℚ),(-1/1:ℚ)⟩,.before⟩
theorem integer_observation_window_0032_valid : IntegerObservation.Valid integerObservationWindow0032 := by decide +kernel

def integerObservationWindow0033 : ObservationWindow :=
  ⟨⟨506,by decide⟩,⟨(-1/1:ℚ),(-15/16:ℚ)⟩,.before⟩
theorem integer_observation_window_0033_valid : IntegerObservation.Valid integerObservationWindow0033 := by decide +kernel

def integerObservationWindow0034 : ObservationWindow :=
  ⟨⟨507,by decide⟩,⟨(-15/16:ℚ),(-7/8:ℚ)⟩,.before⟩
theorem integer_observation_window_0034_valid : IntegerObservation.Valid integerObservationWindow0034 := by decide +kernel

def integerObservationWindow0035 : ObservationWindow :=
  ⟨⟨508,by decide⟩,⟨(-7/8:ℚ),(-13/16:ℚ)⟩,.before⟩
theorem integer_observation_window_0035_valid : IntegerObservation.Valid integerObservationWindow0035 := by decide +kernel

def integerObservationWindowsBatch05 : List ObservationWindow := [integerObservationWindow0030,integerObservationWindow0031,integerObservationWindow0032,integerObservationWindow0033,integerObservationWindow0034,integerObservationWindow0035]
theorem integer_observation_windows_batch05_valid : ∀ w ∈ integerObservationWindowsBatch05,IntegerObservation.Valid w := by
  intro w hw
  simp only [integerObservationWindowsBatch05,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact integer_observation_window_0030_valid
  · exact integer_observation_window_0031_valid
  · exact integer_observation_window_0032_valid
  · exact integer_observation_window_0033_valid
  · exact integer_observation_window_0034_valid
  · exact integer_observation_window_0035_valid

theorem integer_observation_windows_batch05_chain :
    ObservationChain (-19/16:ℚ) (-13/16:ℚ) integerObservationWindowsBatch05 := by decide +kernel

end Mukanov.Bosonic

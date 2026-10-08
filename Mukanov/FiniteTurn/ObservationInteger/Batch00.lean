import Mukanov.Bosonic.IntegerObservationWindows

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 100000000
namespace Mukanov.Bosonic

def integerObservationWindow0000 : ObservationWindow :=
  ⟨⟨473,by decide⟩,⟨(-3/1:ℚ),(-95/32:ℚ)⟩,.before⟩
theorem integer_observation_window_0000_valid : IntegerObservation.Valid integerObservationWindow0000 := by decide +kernel

def integerObservationWindow0001 : ObservationWindow :=
  ⟨⟨474,by decide⟩,⟨(-95/32:ℚ),(-47/16:ℚ)⟩,.before⟩
theorem integer_observation_window_0001_valid : IntegerObservation.Valid integerObservationWindow0001 := by decide +kernel

def integerObservationWindow0002 : ObservationWindow :=
  ⟨⟨475,by decide⟩,⟨(-47/16:ℚ),(-23/8:ℚ)⟩,.before⟩
theorem integer_observation_window_0002_valid : IntegerObservation.Valid integerObservationWindow0002 := by decide +kernel

def integerObservationWindow0003 : ObservationWindow :=
  ⟨⟨476,by decide⟩,⟨(-23/8:ℚ),(-45/16:ℚ)⟩,.before⟩
theorem integer_observation_window_0003_valid : IntegerObservation.Valid integerObservationWindow0003 := by decide +kernel

def integerObservationWindow0004 : ObservationWindow :=
  ⟨⟨477,by decide⟩,⟨(-45/16:ℚ),(-11/4:ℚ)⟩,.before⟩
theorem integer_observation_window_0004_valid : IntegerObservation.Valid integerObservationWindow0004 := by decide +kernel

def integerObservationWindow0005 : ObservationWindow :=
  ⟨⟨478,by decide⟩,⟨(-11/4:ℚ),(-43/16:ℚ)⟩,.before⟩
theorem integer_observation_window_0005_valid : IntegerObservation.Valid integerObservationWindow0005 := by decide +kernel

def integerObservationWindowsBatch00 : List ObservationWindow := [integerObservationWindow0000,integerObservationWindow0001,integerObservationWindow0002,integerObservationWindow0003,integerObservationWindow0004,integerObservationWindow0005]
theorem integer_observation_windows_batch00_valid : ∀ w ∈ integerObservationWindowsBatch00,IntegerObservation.Valid w := by
  intro w hw
  simp only [integerObservationWindowsBatch00,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact integer_observation_window_0000_valid
  · exact integer_observation_window_0001_valid
  · exact integer_observation_window_0002_valid
  · exact integer_observation_window_0003_valid
  · exact integer_observation_window_0004_valid
  · exact integer_observation_window_0005_valid

theorem integer_observation_windows_batch00_chain :
    ObservationChain (-3/1:ℚ) (-43/16:ℚ) integerObservationWindowsBatch00 := by decide +kernel

end Mukanov.Bosonic

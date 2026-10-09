import Mukanov.Bosonic.IntegerObservationWindows

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 100000000
namespace Mukanov.Bosonic

def integerObservationWindow0006 : ObservationWindow :=
  ⟨⟨479,by decide⟩,⟨(-43/16:ℚ),(-21/8:ℚ)⟩,.before⟩
theorem integer_observation_window_0006_valid : IntegerObservation.Valid integerObservationWindow0006 := by decide +kernel

def integerObservationWindow0007 : ObservationWindow :=
  ⟨⟨480,by decide⟩,⟨(-21/8:ℚ),(-41/16:ℚ)⟩,.before⟩
theorem integer_observation_window_0007_valid : IntegerObservation.Valid integerObservationWindow0007 := by decide +kernel

def integerObservationWindow0008 : ObservationWindow :=
  ⟨⟨481,by decide⟩,⟨(-41/16:ℚ),(-5/2:ℚ)⟩,.before⟩
theorem integer_observation_window_0008_valid : IntegerObservation.Valid integerObservationWindow0008 := by decide +kernel

def integerObservationWindow0009 : ObservationWindow :=
  ⟨⟨482,by decide⟩,⟨(-5/2:ℚ),(-39/16:ℚ)⟩,.before⟩
theorem integer_observation_window_0009_valid : IntegerObservation.Valid integerObservationWindow0009 := by decide +kernel

def integerObservationWindow0010 : ObservationWindow :=
  ⟨⟨483,by decide⟩,⟨(-39/16:ℚ),(-19/8:ℚ)⟩,.before⟩
theorem integer_observation_window_0010_valid : IntegerObservation.Valid integerObservationWindow0010 := by decide +kernel

def integerObservationWindow0011 : ObservationWindow :=
  ⟨⟨484,by decide⟩,⟨(-19/8:ℚ),(-37/16:ℚ)⟩,.before⟩
theorem integer_observation_window_0011_valid : IntegerObservation.Valid integerObservationWindow0011 := by decide +kernel

def integerObservationWindowsBatch01 : List ObservationWindow := [integerObservationWindow0006,integerObservationWindow0007,integerObservationWindow0008,integerObservationWindow0009,integerObservationWindow0010,integerObservationWindow0011]
theorem integer_observation_windows_batch01_valid : ∀ w ∈ integerObservationWindowsBatch01,IntegerObservation.Valid w := by
  intro w hw
  simp only [integerObservationWindowsBatch01,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact integer_observation_window_0006_valid
  · exact integer_observation_window_0007_valid
  · exact integer_observation_window_0008_valid
  · exact integer_observation_window_0009_valid
  · exact integer_observation_window_0010_valid
  · exact integer_observation_window_0011_valid

theorem integer_observation_windows_batch01_chain :
    ObservationChain (-43/16:ℚ) (-37/16:ℚ) integerObservationWindowsBatch01 := by decide +kernel

end Mukanov.Bosonic

import Mukanov.Bosonic.IntegerObservationWindows

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 100000000
namespace Mukanov.Bosonic

def integerObservationWindow0012 : ObservationWindow :=
  ⟨⟨485,by decide⟩,⟨(-37/16:ℚ),(-9/4:ℚ)⟩,.before⟩
theorem integer_observation_window_0012_valid : IntegerObservation.Valid integerObservationWindow0012 := by decide +kernel

def integerObservationWindow0013 : ObservationWindow :=
  ⟨⟨486,by decide⟩,⟨(-9/4:ℚ),(-35/16:ℚ)⟩,.before⟩
theorem integer_observation_window_0013_valid : IntegerObservation.Valid integerObservationWindow0013 := by decide +kernel

def integerObservationWindow0014 : ObservationWindow :=
  ⟨⟨487,by decide⟩,⟨(-35/16:ℚ),(-17/8:ℚ)⟩,.before⟩
theorem integer_observation_window_0014_valid : IntegerObservation.Valid integerObservationWindow0014 := by decide +kernel

def integerObservationWindow0015 : ObservationWindow :=
  ⟨⟨488,by decide⟩,⟨(-17/8:ℚ),(-33/16:ℚ)⟩,.before⟩
theorem integer_observation_window_0015_valid : IntegerObservation.Valid integerObservationWindow0015 := by decide +kernel

def integerObservationWindow0016 : ObservationWindow :=
  ⟨⟨489,by decide⟩,⟨(-33/16:ℚ),(-2/1:ℚ)⟩,.before⟩
theorem integer_observation_window_0016_valid : IntegerObservation.Valid integerObservationWindow0016 := by decide +kernel

def integerObservationWindow0017 : ObservationWindow :=
  ⟨⟨490,by decide⟩,⟨(-2/1:ℚ),(-31/16:ℚ)⟩,.before⟩
theorem integer_observation_window_0017_valid : IntegerObservation.Valid integerObservationWindow0017 := by decide +kernel

def integerObservationWindowsBatch02 : List ObservationWindow := [integerObservationWindow0012,integerObservationWindow0013,integerObservationWindow0014,integerObservationWindow0015,integerObservationWindow0016,integerObservationWindow0017]
theorem integer_observation_windows_batch02_valid : ∀ w ∈ integerObservationWindowsBatch02,IntegerObservation.Valid w := by
  intro w hw
  simp only [integerObservationWindowsBatch02,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact integer_observation_window_0012_valid
  · exact integer_observation_window_0013_valid
  · exact integer_observation_window_0014_valid
  · exact integer_observation_window_0015_valid
  · exact integer_observation_window_0016_valid
  · exact integer_observation_window_0017_valid

theorem integer_observation_windows_batch02_chain :
    ObservationChain (-37/16:ℚ) (-31/16:ℚ) integerObservationWindowsBatch02 := by decide +kernel

end Mukanov.Bosonic

import Mukanov.Bosonic.IntegerObservationWindows

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 100000000
namespace Mukanov.Bosonic

def integerObservationWindow0018 : ObservationWindow :=
  ⟨⟨491,by decide⟩,⟨(-31/16:ℚ),(-15/8:ℚ)⟩,.before⟩
theorem integer_observation_window_0018_valid : IntegerObservation.Valid integerObservationWindow0018 := by decide +kernel

def integerObservationWindow0019 : ObservationWindow :=
  ⟨⟨492,by decide⟩,⟨(-15/8:ℚ),(-29/16:ℚ)⟩,.before⟩
theorem integer_observation_window_0019_valid : IntegerObservation.Valid integerObservationWindow0019 := by decide +kernel

def integerObservationWindow0020 : ObservationWindow :=
  ⟨⟨493,by decide⟩,⟨(-29/16:ℚ),(-7/4:ℚ)⟩,.before⟩
theorem integer_observation_window_0020_valid : IntegerObservation.Valid integerObservationWindow0020 := by decide +kernel

def integerObservationWindow0021 : ObservationWindow :=
  ⟨⟨494,by decide⟩,⟨(-7/4:ℚ),(-27/16:ℚ)⟩,.before⟩
theorem integer_observation_window_0021_valid : IntegerObservation.Valid integerObservationWindow0021 := by decide +kernel

def integerObservationWindow0022 : ObservationWindow :=
  ⟨⟨495,by decide⟩,⟨(-27/16:ℚ),(-13/8:ℚ)⟩,.before⟩
theorem integer_observation_window_0022_valid : IntegerObservation.Valid integerObservationWindow0022 := by decide +kernel

def integerObservationWindow0023 : ObservationWindow :=
  ⟨⟨496,by decide⟩,⟨(-13/8:ℚ),(-25/16:ℚ)⟩,.before⟩
theorem integer_observation_window_0023_valid : IntegerObservation.Valid integerObservationWindow0023 := by decide +kernel

def integerObservationWindowsBatch03 : List ObservationWindow := [integerObservationWindow0018,integerObservationWindow0019,integerObservationWindow0020,integerObservationWindow0021,integerObservationWindow0022,integerObservationWindow0023]
theorem integer_observation_windows_batch03_valid : ∀ w ∈ integerObservationWindowsBatch03,IntegerObservation.Valid w := by
  intro w hw
  simp only [integerObservationWindowsBatch03,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact integer_observation_window_0018_valid
  · exact integer_observation_window_0019_valid
  · exact integer_observation_window_0020_valid
  · exact integer_observation_window_0021_valid
  · exact integer_observation_window_0022_valid
  · exact integer_observation_window_0023_valid

theorem integer_observation_windows_batch03_chain :
    ObservationChain (-31/16:ℚ) (-25/16:ℚ) integerObservationWindowsBatch03 := by decide +kernel

end Mukanov.Bosonic

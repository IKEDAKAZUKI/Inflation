import Mukanov.Bosonic.IntegerObservationWindows

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 100000000
namespace Mukanov.Bosonic

def integerObservationWindow0024 : ObservationWindow :=
  ⟨⟨497,by decide⟩,⟨(-25/16:ℚ),(-3/2:ℚ)⟩,.before⟩
theorem integer_observation_window_0024_valid : IntegerObservation.Valid integerObservationWindow0024 := by decide +kernel

def integerObservationWindow0025 : ObservationWindow :=
  ⟨⟨498,by decide⟩,⟨(-3/2:ℚ),(-23/16:ℚ)⟩,.before⟩
theorem integer_observation_window_0025_valid : IntegerObservation.Valid integerObservationWindow0025 := by decide +kernel

def integerObservationWindow0026 : ObservationWindow :=
  ⟨⟨499,by decide⟩,⟨(-23/16:ℚ),(-11/8:ℚ)⟩,.before⟩
theorem integer_observation_window_0026_valid : IntegerObservation.Valid integerObservationWindow0026 := by decide +kernel

def integerObservationWindow0027 : ObservationWindow :=
  ⟨⟨500,by decide⟩,⟨(-11/8:ℚ),(-21/16:ℚ)⟩,.before⟩
theorem integer_observation_window_0027_valid : IntegerObservation.Valid integerObservationWindow0027 := by decide +kernel

def integerObservationWindow0028 : ObservationWindow :=
  ⟨⟨501,by decide⟩,⟨(-21/16:ℚ),(-5/4:ℚ)⟩,.before⟩
theorem integer_observation_window_0028_valid : IntegerObservation.Valid integerObservationWindow0028 := by decide +kernel

def integerObservationWindow0029 : ObservationWindow :=
  ⟨⟨502,by decide⟩,⟨(-5/4:ℚ),(-19/16:ℚ)⟩,.before⟩
theorem integer_observation_window_0029_valid : IntegerObservation.Valid integerObservationWindow0029 := by decide +kernel

def integerObservationWindowsBatch04 : List ObservationWindow := [integerObservationWindow0024,integerObservationWindow0025,integerObservationWindow0026,integerObservationWindow0027,integerObservationWindow0028,integerObservationWindow0029]
theorem integer_observation_windows_batch04_valid : ∀ w ∈ integerObservationWindowsBatch04,IntegerObservation.Valid w := by
  intro w hw
  simp only [integerObservationWindowsBatch04,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact integer_observation_window_0024_valid
  · exact integer_observation_window_0025_valid
  · exact integer_observation_window_0026_valid
  · exact integer_observation_window_0027_valid
  · exact integer_observation_window_0028_valid
  · exact integer_observation_window_0029_valid

theorem integer_observation_windows_batch04_chain :
    ObservationChain (-25/16:ℚ) (-19/16:ℚ) integerObservationWindowsBatch04 := by decide +kernel

end Mukanov.Bosonic

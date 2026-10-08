import Mukanov.Bosonic.ObservationCertificates
import Mukanov.FiniteTurn.Observation.Batch04

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 100000000
namespace Mukanov.Bosonic

def observationWindow0036 : ObservationWindow :=
  ⟨⟨509,by decide⟩,⟨(-13/16:ℚ),(-3/4:ℚ)⟩,.before⟩
theorem observation_window_0036_valid : observationWindow0036.Valid := by decide +kernel

def observationWindow0037 : ObservationWindow :=
  ⟨⟨510,by decide⟩,⟨(-3/4:ℚ),(-11/16:ℚ)⟩,.before⟩
theorem observation_window_0037_valid : observationWindow0037.Valid := by decide +kernel

def observationWindow0038 : ObservationWindow :=
  ⟨⟨511,by decide⟩,⟨(-11/16:ℚ),(-5/8:ℚ)⟩,.before⟩
theorem observation_window_0038_valid : observationWindow0038.Valid := by decide +kernel

def observationWindow0039 : ObservationWindow :=
  ⟨⟨512,by decide⟩,⟨(-5/8:ℚ),(-9/16:ℚ)⟩,.before⟩
theorem observation_window_0039_valid : observationWindow0039.Valid := by decide +kernel

def observationWindow0040 : ObservationWindow :=
  ⟨⟨513,by decide⟩,⟨(-9/16:ℚ),(-1/2:ℚ)⟩,.before⟩
theorem observation_window_0040_valid : observationWindow0040.Valid := by decide +kernel

def observationWindow0041 : ObservationWindow :=
  ⟨⟨514,by decide⟩,⟨(-1/2:ℚ),(-7/16:ℚ)⟩,.before⟩
theorem observation_window_0041_valid : observationWindow0041.Valid := by decide +kernel

def observationWindowsBatch06 : List ObservationWindow := [observationWindow0036,observationWindow0037,observationWindow0038,observationWindow0039,observationWindow0040,observationWindow0041]
theorem observation_windows_batch06_valid : ∀ w ∈ observationWindowsBatch06,w.Valid := by
  intro w hw
  simp only [observationWindowsBatch06,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact observation_window_0036_valid
  · exact observation_window_0037_valid
  · exact observation_window_0038_valid
  · exact observation_window_0039_valid
  · exact observation_window_0040_valid
  · exact observation_window_0041_valid

theorem observation_windows_batch06_chain :
    ObservationChain (-13/16:ℚ) (-7/16:ℚ) observationWindowsBatch06 := by decide +kernel

end Mukanov.Bosonic

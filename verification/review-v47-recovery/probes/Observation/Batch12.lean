import Mukanov.Bosonic.ObservationCertificates
import Mukanov.FiniteTurn.Observation.Batch10

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 100000000
namespace Mukanov.Bosonic

def observationWindow0072 : ObservationWindow :=
  ⟨⟨541,by decide⟩,⟨(19/16:ℚ),(5/4:ℚ)⟩,.after⟩
theorem observation_window_0072_valid : observationWindow0072.Valid := by decide +kernel

def observationWindow0073 : ObservationWindow :=
  ⟨⟨542,by decide⟩,⟨(5/4:ℚ),(21/16:ℚ)⟩,.after⟩
theorem observation_window_0073_valid : observationWindow0073.Valid := by decide +kernel

def observationWindow0074 : ObservationWindow :=
  ⟨⟨543,by decide⟩,⟨(21/16:ℚ),(11/8:ℚ)⟩,.after⟩
theorem observation_window_0074_valid : observationWindow0074.Valid := by decide +kernel

def observationWindow0075 : ObservationWindow :=
  ⟨⟨544,by decide⟩,⟨(11/8:ℚ),(23/16:ℚ)⟩,.after⟩
theorem observation_window_0075_valid : observationWindow0075.Valid := by decide +kernel

def observationWindow0076 : ObservationWindow :=
  ⟨⟨545,by decide⟩,⟨(23/16:ℚ),(3/2:ℚ)⟩,.after⟩
theorem observation_window_0076_valid : observationWindow0076.Valid := by decide +kernel

def observationWindow0077 : ObservationWindow :=
  ⟨⟨546,by decide⟩,⟨(3/2:ℚ),(25/16:ℚ)⟩,.after⟩
theorem observation_window_0077_valid : observationWindow0077.Valid := by decide +kernel

def observationWindowsBatch12 : List ObservationWindow := [observationWindow0072,observationWindow0073,observationWindow0074,observationWindow0075,observationWindow0076,observationWindow0077]
theorem observation_windows_batch12_valid : ∀ w ∈ observationWindowsBatch12,w.Valid := by
  intro w hw
  simp only [observationWindowsBatch12,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact observation_window_0072_valid
  · exact observation_window_0073_valid
  · exact observation_window_0074_valid
  · exact observation_window_0075_valid
  · exact observation_window_0076_valid
  · exact observation_window_0077_valid

theorem observation_windows_batch12_chain :
    ObservationChain (19/16:ℚ) (25/16:ℚ) observationWindowsBatch12 := by decide +kernel

end Mukanov.Bosonic

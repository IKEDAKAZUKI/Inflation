import Mukanov.Bosonic.ObservationCertificates
import Mukanov.FiniteTurn.Observation.Batch17

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 100000000
namespace Mukanov.Bosonic

def observationWindow0114 : ObservationWindow :=
  ⟨⟨583,by decide⟩,⟨(61/16:ℚ),(31/8:ℚ)⟩,.after⟩
theorem observation_window_0114_valid : observationWindow0114.Valid := by decide +kernel

def observationWindow0115 : ObservationWindow :=
  ⟨⟨584,by decide⟩,⟨(31/8:ℚ),(63/16:ℚ)⟩,.after⟩
theorem observation_window_0115_valid : observationWindow0115.Valid := by decide +kernel

def observationWindow0116 : ObservationWindow :=
  ⟨⟨585,by decide⟩,⟨(63/16:ℚ),(4/1:ℚ)⟩,.after⟩
theorem observation_window_0116_valid : observationWindow0116.Valid := by decide +kernel

def observationWindow0117 : ObservationWindow :=
  ⟨⟨586,by decide⟩,⟨(4/1:ℚ),(65/16:ℚ)⟩,.after⟩
theorem observation_window_0117_valid : observationWindow0117.Valid := by decide +kernel

def observationWindow0118 : ObservationWindow :=
  ⟨⟨587,by decide⟩,⟨(65/16:ℚ),(33/8:ℚ)⟩,.after⟩
theorem observation_window_0118_valid : observationWindow0118.Valid := by decide +kernel

def observationWindow0119 : ObservationWindow :=
  ⟨⟨588,by decide⟩,⟨(33/8:ℚ),(67/16:ℚ)⟩,.after⟩
theorem observation_window_0119_valid : observationWindow0119.Valid := by decide +kernel

def observationWindowsBatch19 : List ObservationWindow := [observationWindow0114,observationWindow0115,observationWindow0116,observationWindow0117,observationWindow0118,observationWindow0119]
theorem observation_windows_batch19_valid : ∀ w ∈ observationWindowsBatch19,w.Valid := by
  intro w hw
  simp only [observationWindowsBatch19,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact observation_window_0114_valid
  · exact observation_window_0115_valid
  · exact observation_window_0116_valid
  · exact observation_window_0117_valid
  · exact observation_window_0118_valid
  · exact observation_window_0119_valid

theorem observation_windows_batch19_chain :
    ObservationChain (61/16:ℚ) (67/16:ℚ) observationWindowsBatch19 := by decide +kernel

end Mukanov.Bosonic

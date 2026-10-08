import Mukanov.Bosonic.ObservationCertificates
import Mukanov.FiniteTurn.Observation.Batch21

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 100000000
namespace Mukanov.Bosonic

def observationWindow0138 : ObservationWindow :=
  ⟨⟨607,by decide⟩,⟨(85/16:ℚ),(43/8:ℚ)⟩,.after⟩
theorem observation_window_0138_valid : observationWindow0138.Valid := by decide +kernel

def observationWindow0139 : ObservationWindow :=
  ⟨⟨608,by decide⟩,⟨(43/8:ℚ),(87/16:ℚ)⟩,.after⟩
theorem observation_window_0139_valid : observationWindow0139.Valid := by decide +kernel

def observationWindow0140 : ObservationWindow :=
  ⟨⟨609,by decide⟩,⟨(87/16:ℚ),(11/2:ℚ)⟩,.after⟩
theorem observation_window_0140_valid : observationWindow0140.Valid := by decide +kernel

def observationWindow0141 : ObservationWindow :=
  ⟨⟨610,by decide⟩,⟨(11/2:ℚ),(89/16:ℚ)⟩,.after⟩
theorem observation_window_0141_valid : observationWindow0141.Valid := by decide +kernel

def observationWindow0142 : ObservationWindow :=
  ⟨⟨611,by decide⟩,⟨(89/16:ℚ),(45/8:ℚ)⟩,.after⟩
theorem observation_window_0142_valid : observationWindow0142.Valid := by decide +kernel

def observationWindow0143 : ObservationWindow :=
  ⟨⟨612,by decide⟩,⟨(45/8:ℚ),(91/16:ℚ)⟩,.after⟩
theorem observation_window_0143_valid : observationWindow0143.Valid := by decide +kernel

def observationWindowsBatch23 : List ObservationWindow := [observationWindow0138,observationWindow0139,observationWindow0140,observationWindow0141,observationWindow0142,observationWindow0143]
theorem observation_windows_batch23_valid : ∀ w ∈ observationWindowsBatch23,w.Valid := by
  intro w hw
  simp only [observationWindowsBatch23,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact observation_window_0138_valid
  · exact observation_window_0139_valid
  · exact observation_window_0140_valid
  · exact observation_window_0141_valid
  · exact observation_window_0142_valid
  · exact observation_window_0143_valid

theorem observation_windows_batch23_chain :
    ObservationChain (85/16:ℚ) (91/16:ℚ) observationWindowsBatch23 := by decide +kernel

end Mukanov.Bosonic

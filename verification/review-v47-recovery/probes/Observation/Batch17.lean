import Mukanov.Bosonic.ObservationCertificates
import Mukanov.FiniteTurn.Observation.Batch15

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 100000000
namespace Mukanov.Bosonic

def observationWindow0102 : ObservationWindow :=
  ⟨⟨571,by decide⟩,⟨(49/16:ℚ),(25/8:ℚ)⟩,.after⟩
theorem observation_window_0102_valid : observationWindow0102.Valid := by decide +kernel

def observationWindow0103 : ObservationWindow :=
  ⟨⟨572,by decide⟩,⟨(25/8:ℚ),(51/16:ℚ)⟩,.after⟩
theorem observation_window_0103_valid : observationWindow0103.Valid := by decide +kernel

def observationWindow0104 : ObservationWindow :=
  ⟨⟨573,by decide⟩,⟨(51/16:ℚ),(13/4:ℚ)⟩,.after⟩
theorem observation_window_0104_valid : observationWindow0104.Valid := by decide +kernel

def observationWindow0105 : ObservationWindow :=
  ⟨⟨574,by decide⟩,⟨(13/4:ℚ),(53/16:ℚ)⟩,.after⟩
theorem observation_window_0105_valid : observationWindow0105.Valid := by decide +kernel

def observationWindow0106 : ObservationWindow :=
  ⟨⟨575,by decide⟩,⟨(53/16:ℚ),(27/8:ℚ)⟩,.after⟩
theorem observation_window_0106_valid : observationWindow0106.Valid := by decide +kernel

def observationWindow0107 : ObservationWindow :=
  ⟨⟨576,by decide⟩,⟨(27/8:ℚ),(55/16:ℚ)⟩,.after⟩
theorem observation_window_0107_valid : observationWindow0107.Valid := by decide +kernel

def observationWindowsBatch17 : List ObservationWindow := [observationWindow0102,observationWindow0103,observationWindow0104,observationWindow0105,observationWindow0106,observationWindow0107]
theorem observation_windows_batch17_valid : ∀ w ∈ observationWindowsBatch17,w.Valid := by
  intro w hw
  simp only [observationWindowsBatch17,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact observation_window_0102_valid
  · exact observation_window_0103_valid
  · exact observation_window_0104_valid
  · exact observation_window_0105_valid
  · exact observation_window_0106_valid
  · exact observation_window_0107_valid

theorem observation_windows_batch17_chain :
    ObservationChain (49/16:ℚ) (55/16:ℚ) observationWindowsBatch17 := by decide +kernel

end Mukanov.Bosonic

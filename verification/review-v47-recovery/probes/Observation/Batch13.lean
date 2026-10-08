import Mukanov.Bosonic.ObservationCertificates
import Mukanov.FiniteTurn.Observation.Batch11

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 100000000
namespace Mukanov.Bosonic

def observationWindow0078 : ObservationWindow :=
  ⟨⟨547,by decide⟩,⟨(25/16:ℚ),(13/8:ℚ)⟩,.after⟩
theorem observation_window_0078_valid : observationWindow0078.Valid := by decide +kernel

def observationWindow0079 : ObservationWindow :=
  ⟨⟨548,by decide⟩,⟨(13/8:ℚ),(27/16:ℚ)⟩,.after⟩
theorem observation_window_0079_valid : observationWindow0079.Valid := by decide +kernel

def observationWindow0080 : ObservationWindow :=
  ⟨⟨549,by decide⟩,⟨(27/16:ℚ),(7/4:ℚ)⟩,.after⟩
theorem observation_window_0080_valid : observationWindow0080.Valid := by decide +kernel

def observationWindow0081 : ObservationWindow :=
  ⟨⟨550,by decide⟩,⟨(7/4:ℚ),(29/16:ℚ)⟩,.after⟩
theorem observation_window_0081_valid : observationWindow0081.Valid := by decide +kernel

def observationWindow0082 : ObservationWindow :=
  ⟨⟨551,by decide⟩,⟨(29/16:ℚ),(15/8:ℚ)⟩,.after⟩
theorem observation_window_0082_valid : observationWindow0082.Valid := by decide +kernel

def observationWindow0083 : ObservationWindow :=
  ⟨⟨552,by decide⟩,⟨(15/8:ℚ),(31/16:ℚ)⟩,.after⟩
theorem observation_window_0083_valid : observationWindow0083.Valid := by decide +kernel

def observationWindowsBatch13 : List ObservationWindow := [observationWindow0078,observationWindow0079,observationWindow0080,observationWindow0081,observationWindow0082,observationWindow0083]
theorem observation_windows_batch13_valid : ∀ w ∈ observationWindowsBatch13,w.Valid := by
  intro w hw
  simp only [observationWindowsBatch13,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact observation_window_0078_valid
  · exact observation_window_0079_valid
  · exact observation_window_0080_valid
  · exact observation_window_0081_valid
  · exact observation_window_0082_valid
  · exact observation_window_0083_valid

theorem observation_windows_batch13_chain :
    ObservationChain (25/16:ℚ) (31/16:ℚ) observationWindowsBatch13 := by decide +kernel

end Mukanov.Bosonic

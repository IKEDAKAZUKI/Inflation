import Mukanov.Bosonic.ObservationCertificates
import Mukanov.FiniteTurn.Observation.Batch22

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 100000000
namespace Mukanov.Bosonic

def observationWindow0144 : ObservationWindow :=
  ⟨⟨613,by decide⟩,⟨(91/16:ℚ),(23/4:ℚ)⟩,.after⟩
theorem observation_window_0144_valid : observationWindow0144.Valid := by decide +kernel

def observationWindow0145 : ObservationWindow :=
  ⟨⟨614,by decide⟩,⟨(23/4:ℚ),(93/16:ℚ)⟩,.after⟩
theorem observation_window_0145_valid : observationWindow0145.Valid := by decide +kernel

def observationWindow0146 : ObservationWindow :=
  ⟨⟨615,by decide⟩,⟨(93/16:ℚ),(47/8:ℚ)⟩,.after⟩
theorem observation_window_0146_valid : observationWindow0146.Valid := by decide +kernel

def observationWindow0147 : ObservationWindow :=
  ⟨⟨616,by decide⟩,⟨(47/8:ℚ),(95/16:ℚ)⟩,.after⟩
theorem observation_window_0147_valid : observationWindow0147.Valid := by decide +kernel

def observationWindow0148 : ObservationWindow :=
  ⟨⟨617,by decide⟩,⟨(95/16:ℚ),(6/1:ℚ)⟩,.after⟩
theorem observation_window_0148_valid : observationWindow0148.Valid := by decide +kernel

def observationWindowsBatch24 : List ObservationWindow := [observationWindow0144,observationWindow0145,observationWindow0146,observationWindow0147,observationWindow0148]
theorem observation_windows_batch24_valid : ∀ w ∈ observationWindowsBatch24,w.Valid := by
  intro w hw
  simp only [observationWindowsBatch24,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · exact observation_window_0144_valid
  · exact observation_window_0145_valid
  · exact observation_window_0146_valid
  · exact observation_window_0147_valid
  · exact observation_window_0148_valid

theorem observation_windows_batch24_chain :
    ObservationChain (91/16:ℚ) (6/1:ℚ) observationWindowsBatch24 := by decide +kernel

end Mukanov.Bosonic

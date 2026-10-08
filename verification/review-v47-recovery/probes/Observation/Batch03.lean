import Mukanov.Bosonic.ObservationCertificates
import Mukanov.FiniteTurn.Observation.Batch01

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 100000000
namespace Mukanov.Bosonic

def observationWindow0018 : ObservationWindow :=
  ⟨⟨491,by decide⟩,⟨(-31/16:ℚ),(-15/8:ℚ)⟩,.before⟩
theorem observation_window_0018_valid : observationWindow0018.Valid := by decide +kernel

def observationWindow0019 : ObservationWindow :=
  ⟨⟨492,by decide⟩,⟨(-15/8:ℚ),(-29/16:ℚ)⟩,.before⟩
theorem observation_window_0019_valid : observationWindow0019.Valid := by decide +kernel

def observationWindow0020 : ObservationWindow :=
  ⟨⟨493,by decide⟩,⟨(-29/16:ℚ),(-7/4:ℚ)⟩,.before⟩
theorem observation_window_0020_valid : observationWindow0020.Valid := by decide +kernel

def observationWindow0021 : ObservationWindow :=
  ⟨⟨494,by decide⟩,⟨(-7/4:ℚ),(-27/16:ℚ)⟩,.before⟩
theorem observation_window_0021_valid : observationWindow0021.Valid := by decide +kernel

def observationWindow0022 : ObservationWindow :=
  ⟨⟨495,by decide⟩,⟨(-27/16:ℚ),(-13/8:ℚ)⟩,.before⟩
theorem observation_window_0022_valid : observationWindow0022.Valid := by decide +kernel

def observationWindow0023 : ObservationWindow :=
  ⟨⟨496,by decide⟩,⟨(-13/8:ℚ),(-25/16:ℚ)⟩,.before⟩
theorem observation_window_0023_valid : observationWindow0023.Valid := by decide +kernel

def observationWindowsBatch03 : List ObservationWindow := [observationWindow0018,observationWindow0019,observationWindow0020,observationWindow0021,observationWindow0022,observationWindow0023]
theorem observation_windows_batch03_valid : ∀ w ∈ observationWindowsBatch03,w.Valid := by
  intro w hw
  simp only [observationWindowsBatch03,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact observation_window_0018_valid
  · exact observation_window_0019_valid
  · exact observation_window_0020_valid
  · exact observation_window_0021_valid
  · exact observation_window_0022_valid
  · exact observation_window_0023_valid

theorem observation_windows_batch03_chain :
    ObservationChain (-31/16:ℚ) (-25/16:ℚ) observationWindowsBatch03 := by decide +kernel

end Mukanov.Bosonic

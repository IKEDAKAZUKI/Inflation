import Mukanov.Bosonic.ObservationCertificates
import Mukanov.FiniteTurn.Observation.Batch00

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 100000000
namespace Mukanov.Bosonic

def observationWindow0012 : ObservationWindow :=
  ⟨⟨485,by decide⟩,⟨(-37/16:ℚ),(-9/4:ℚ)⟩,.before⟩
theorem observation_window_0012_valid : observationWindow0012.Valid := by decide +kernel

def observationWindow0013 : ObservationWindow :=
  ⟨⟨486,by decide⟩,⟨(-9/4:ℚ),(-35/16:ℚ)⟩,.before⟩
theorem observation_window_0013_valid : observationWindow0013.Valid := by decide +kernel

def observationWindow0014 : ObservationWindow :=
  ⟨⟨487,by decide⟩,⟨(-35/16:ℚ),(-17/8:ℚ)⟩,.before⟩
theorem observation_window_0014_valid : observationWindow0014.Valid := by decide +kernel

def observationWindow0015 : ObservationWindow :=
  ⟨⟨488,by decide⟩,⟨(-17/8:ℚ),(-33/16:ℚ)⟩,.before⟩
theorem observation_window_0015_valid : observationWindow0015.Valid := by decide +kernel

def observationWindow0016 : ObservationWindow :=
  ⟨⟨489,by decide⟩,⟨(-33/16:ℚ),(-2/1:ℚ)⟩,.before⟩
theorem observation_window_0016_valid : observationWindow0016.Valid := by decide +kernel

def observationWindow0017 : ObservationWindow :=
  ⟨⟨490,by decide⟩,⟨(-2/1:ℚ),(-31/16:ℚ)⟩,.before⟩
theorem observation_window_0017_valid : observationWindow0017.Valid := by decide +kernel

def observationWindowsBatch02 : List ObservationWindow := [observationWindow0012,observationWindow0013,observationWindow0014,observationWindow0015,observationWindow0016,observationWindow0017]
theorem observation_windows_batch02_valid : ∀ w ∈ observationWindowsBatch02,w.Valid := by
  intro w hw
  simp only [observationWindowsBatch02,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact observation_window_0012_valid
  · exact observation_window_0013_valid
  · exact observation_window_0014_valid
  · exact observation_window_0015_valid
  · exact observation_window_0016_valid
  · exact observation_window_0017_valid

theorem observation_windows_batch02_chain :
    ObservationChain (-37/16:ℚ) (-31/16:ℚ) observationWindowsBatch02 := by decide +kernel

end Mukanov.Bosonic

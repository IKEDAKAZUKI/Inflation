import Mukanov.Bosonic.ObservationCertificates

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 100000000
namespace Mukanov.Bosonic

def observationWindow0000 : ObservationWindow :=
  ⟨⟨473,by decide⟩,⟨(-3/1:ℚ),(-95/32:ℚ)⟩,.before⟩
theorem observation_window_0000_valid : observationWindow0000.Valid := by decide +kernel

def observationWindow0001 : ObservationWindow :=
  ⟨⟨474,by decide⟩,⟨(-95/32:ℚ),(-47/16:ℚ)⟩,.before⟩
theorem observation_window_0001_valid : observationWindow0001.Valid := by decide +kernel

def observationWindow0002 : ObservationWindow :=
  ⟨⟨475,by decide⟩,⟨(-47/16:ℚ),(-23/8:ℚ)⟩,.before⟩
theorem observation_window_0002_valid : observationWindow0002.Valid := by decide +kernel

def observationWindow0003 : ObservationWindow :=
  ⟨⟨476,by decide⟩,⟨(-23/8:ℚ),(-45/16:ℚ)⟩,.before⟩
theorem observation_window_0003_valid : observationWindow0003.Valid := by decide +kernel

def observationWindow0004 : ObservationWindow :=
  ⟨⟨477,by decide⟩,⟨(-45/16:ℚ),(-11/4:ℚ)⟩,.before⟩
theorem observation_window_0004_valid : observationWindow0004.Valid := by decide +kernel

def observationWindow0005 : ObservationWindow :=
  ⟨⟨478,by decide⟩,⟨(-11/4:ℚ),(-43/16:ℚ)⟩,.before⟩
theorem observation_window_0005_valid : observationWindow0005.Valid := by decide +kernel

def observationWindowsBatch00 : List ObservationWindow := [observationWindow0000,observationWindow0001,observationWindow0002,observationWindow0003,observationWindow0004,observationWindow0005]
theorem observation_windows_batch00_valid : ∀ w ∈ observationWindowsBatch00,w.Valid := by
  intro w hw
  simp only [observationWindowsBatch00,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact observation_window_0000_valid
  · exact observation_window_0001_valid
  · exact observation_window_0002_valid
  · exact observation_window_0003_valid
  · exact observation_window_0004_valid
  · exact observation_window_0005_valid

theorem observation_windows_batch00_chain :
    ObservationChain (-3/1:ℚ) (-43/16:ℚ) observationWindowsBatch00 := by decide +kernel

end Mukanov.Bosonic

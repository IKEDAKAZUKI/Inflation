import Mukanov.Bosonic.ObservationCertificates

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 100000000
namespace Mukanov.Bosonic

def observationWindow0006 : ObservationWindow :=
  ⟨⟨479,by decide⟩,⟨(-43/16:ℚ),(-21/8:ℚ)⟩,.before⟩
theorem observation_window_0006_valid : observationWindow0006.Valid := by decide +kernel

def observationWindow0007 : ObservationWindow :=
  ⟨⟨480,by decide⟩,⟨(-21/8:ℚ),(-41/16:ℚ)⟩,.before⟩
theorem observation_window_0007_valid : observationWindow0007.Valid := by decide +kernel

def observationWindow0008 : ObservationWindow :=
  ⟨⟨481,by decide⟩,⟨(-41/16:ℚ),(-5/2:ℚ)⟩,.before⟩
theorem observation_window_0008_valid : observationWindow0008.Valid := by decide +kernel

def observationWindow0009 : ObservationWindow :=
  ⟨⟨482,by decide⟩,⟨(-5/2:ℚ),(-39/16:ℚ)⟩,.before⟩
theorem observation_window_0009_valid : observationWindow0009.Valid := by decide +kernel

def observationWindow0010 : ObservationWindow :=
  ⟨⟨483,by decide⟩,⟨(-39/16:ℚ),(-19/8:ℚ)⟩,.before⟩
theorem observation_window_0010_valid : observationWindow0010.Valid := by decide +kernel

def observationWindow0011 : ObservationWindow :=
  ⟨⟨484,by decide⟩,⟨(-19/8:ℚ),(-37/16:ℚ)⟩,.before⟩
theorem observation_window_0011_valid : observationWindow0011.Valid := by decide +kernel

def observationWindowsBatch01 : List ObservationWindow := [observationWindow0006,observationWindow0007,observationWindow0008,observationWindow0009,observationWindow0010,observationWindow0011]
theorem observation_windows_batch01_valid : ∀ w ∈ observationWindowsBatch01,w.Valid := by
  intro w hw
  simp only [observationWindowsBatch01,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact observation_window_0006_valid
  · exact observation_window_0007_valid
  · exact observation_window_0008_valid
  · exact observation_window_0009_valid
  · exact observation_window_0010_valid
  · exact observation_window_0011_valid

theorem observation_windows_batch01_chain :
    ObservationChain (-43/16:ℚ) (-37/16:ℚ) observationWindowsBatch01 := by decide +kernel

end Mukanov.Bosonic

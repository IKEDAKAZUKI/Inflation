import Mukanov.Bosonic.ObservationCertificates
import Mukanov.FiniteTurn.Observation.Batch02

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 100000000
namespace Mukanov.Bosonic

def observationWindow0024 : ObservationWindow :=
  ⟨⟨497,by decide⟩,⟨(-25/16:ℚ),(-3/2:ℚ)⟩,.before⟩
theorem observation_window_0024_valid : observationWindow0024.Valid := by decide +kernel

def observationWindow0025 : ObservationWindow :=
  ⟨⟨498,by decide⟩,⟨(-3/2:ℚ),(-23/16:ℚ)⟩,.before⟩
theorem observation_window_0025_valid : observationWindow0025.Valid := by decide +kernel

def observationWindow0026 : ObservationWindow :=
  ⟨⟨499,by decide⟩,⟨(-23/16:ℚ),(-11/8:ℚ)⟩,.before⟩
theorem observation_window_0026_valid : observationWindow0026.Valid := by decide +kernel

def observationWindow0027 : ObservationWindow :=
  ⟨⟨500,by decide⟩,⟨(-11/8:ℚ),(-21/16:ℚ)⟩,.before⟩
theorem observation_window_0027_valid : observationWindow0027.Valid := by decide +kernel

def observationWindow0028 : ObservationWindow :=
  ⟨⟨501,by decide⟩,⟨(-21/16:ℚ),(-5/4:ℚ)⟩,.before⟩
theorem observation_window_0028_valid : observationWindow0028.Valid := by decide +kernel

def observationWindow0029 : ObservationWindow :=
  ⟨⟨502,by decide⟩,⟨(-5/4:ℚ),(-19/16:ℚ)⟩,.before⟩
theorem observation_window_0029_valid : observationWindow0029.Valid := by decide +kernel

def observationWindowsBatch04 : List ObservationWindow := [observationWindow0024,observationWindow0025,observationWindow0026,observationWindow0027,observationWindow0028,observationWindow0029]
theorem observation_windows_batch04_valid : ∀ w ∈ observationWindowsBatch04,w.Valid := by
  intro w hw
  simp only [observationWindowsBatch04,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact observation_window_0024_valid
  · exact observation_window_0025_valid
  · exact observation_window_0026_valid
  · exact observation_window_0027_valid
  · exact observation_window_0028_valid
  · exact observation_window_0029_valid

theorem observation_windows_batch04_chain :
    ObservationChain (-25/16:ℚ) (-19/16:ℚ) observationWindowsBatch04 := by decide +kernel

end Mukanov.Bosonic

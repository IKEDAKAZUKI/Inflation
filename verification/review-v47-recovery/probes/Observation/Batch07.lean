import Mukanov.Bosonic.ObservationCertificates
import Mukanov.FiniteTurn.Observation.Batch05

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 100000000
namespace Mukanov.Bosonic

def observationWindow0042 : ObservationWindow :=
  ⟨⟨515,by decide⟩,⟨(-7/16:ℚ),(-3/8:ℚ)⟩,.before⟩
theorem observation_window_0042_valid : observationWindow0042.Valid := by decide +kernel

def observationWindow0043 : ObservationWindow :=
  ⟨⟨516,by decide⟩,⟨(-3/8:ℚ),(-5/16:ℚ)⟩,.before⟩
theorem observation_window_0043_valid : observationWindow0043.Valid := by decide +kernel

def observationWindow0044 : ObservationWindow :=
  ⟨⟨517,by decide⟩,⟨(-5/16:ℚ),(-575/2048:ℚ)⟩,.before⟩
theorem observation_window_0044_valid : observationWindow0044.Valid := by decide +kernel

def observationWindow0045 : ObservationWindow :=
  ⟨⟨517,by decide⟩,⟨(-575/2048:ℚ),(-1149/4096:ℚ)⟩,.firstRoot⟩
theorem observation_window_0045_valid : observationWindow0045.Valid := by decide +kernel

def observationWindow0046 : ObservationWindow :=
  ⟨⟨517,by decide⟩,⟨(-1149/4096:ℚ),(-1/4:ℚ)⟩,.between⟩
theorem observation_window_0046_valid : observationWindow0046.Valid := by decide +kernel

def observationWindow0047 : ObservationWindow :=
  ⟨⟨518,by decide⟩,⟨(-1/4:ℚ),(-3/16:ℚ)⟩,.between⟩
theorem observation_window_0047_valid : observationWindow0047.Valid := by decide +kernel

def observationWindowsBatch07 : List ObservationWindow := [observationWindow0042,observationWindow0043,observationWindow0044,observationWindow0045,observationWindow0046,observationWindow0047]
theorem observation_windows_batch07_valid : ∀ w ∈ observationWindowsBatch07,w.Valid := by
  intro w hw
  simp only [observationWindowsBatch07,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact observation_window_0042_valid
  · exact observation_window_0043_valid
  · exact observation_window_0044_valid
  · exact observation_window_0045_valid
  · exact observation_window_0046_valid
  · exact observation_window_0047_valid

theorem observation_windows_batch07_chain :
    ObservationChain (-7/16:ℚ) (-3/16:ℚ) observationWindowsBatch07 := by decide +kernel

end Mukanov.Bosonic

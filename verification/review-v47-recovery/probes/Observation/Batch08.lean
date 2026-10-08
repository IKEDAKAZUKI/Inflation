import Mukanov.Bosonic.ObservationCertificates
import Mukanov.FiniteTurn.Observation.Batch06

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 100000000
namespace Mukanov.Bosonic

def observationWindow0048 : ObservationWindow :=
  ⟨⟨519,by decide⟩,⟨(-3/16:ℚ),(-1/8:ℚ)⟩,.between⟩
theorem observation_window_0048_valid : observationWindow0048.Valid := by decide +kernel

def observationWindow0049 : ObservationWindow :=
  ⟨⟨520,by decide⟩,⟨(-1/8:ℚ),(-1/16:ℚ)⟩,.between⟩
theorem observation_window_0049_valid : observationWindow0049.Valid := by decide +kernel

def observationWindow0050 : ObservationWindow :=
  ⟨⟨521,by decide⟩,⟨(-1/16:ℚ),(0/1:ℚ)⟩,.between⟩
theorem observation_window_0050_valid : observationWindow0050.Valid := by decide +kernel

def observationWindow0051 : ObservationWindow :=
  ⟨⟨522,by decide⟩,⟨(0/1:ℚ),(1/16:ℚ)⟩,.between⟩
theorem observation_window_0051_valid : observationWindow0051.Valid := by decide +kernel

def observationWindow0052 : ObservationWindow :=
  ⟨⟨523,by decide⟩,⟨(1/16:ℚ),(1/8:ℚ)⟩,.between⟩
theorem observation_window_0052_valid : observationWindow0052.Valid := by decide +kernel

def observationWindow0053 : ObservationWindow :=
  ⟨⟨524,by decide⟩,⟨(1/8:ℚ),(3/16:ℚ)⟩,.between⟩
theorem observation_window_0053_valid : observationWindow0053.Valid := by decide +kernel

def observationWindowsBatch08 : List ObservationWindow := [observationWindow0048,observationWindow0049,observationWindow0050,observationWindow0051,observationWindow0052,observationWindow0053]
theorem observation_windows_batch08_valid : ∀ w ∈ observationWindowsBatch08,w.Valid := by
  intro w hw
  simp only [observationWindowsBatch08,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact observation_window_0048_valid
  · exact observation_window_0049_valid
  · exact observation_window_0050_valid
  · exact observation_window_0051_valid
  · exact observation_window_0052_valid
  · exact observation_window_0053_valid

theorem observation_windows_batch08_chain :
    ObservationChain (-3/16:ℚ) (3/16:ℚ) observationWindowsBatch08 := by decide +kernel

end Mukanov.Bosonic

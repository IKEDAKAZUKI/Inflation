import Mukanov.Bosonic.ObservationCertificates
import Mukanov.FiniteTurn.Observation.Batch08

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 100000000
namespace Mukanov.Bosonic

def observationWindow0060 : ObservationWindow :=
  ⟨⟨531,by decide⟩,⟨(9/16:ℚ),(5/8:ℚ)⟩,.between⟩
theorem observation_window_0060_valid : observationWindow0060.Valid := by decide +kernel

def observationWindow0061 : ObservationWindow :=
  ⟨⟨532,by decide⟩,⟨(5/8:ℚ),(11/16:ℚ)⟩,.between⟩
theorem observation_window_0061_valid : observationWindow0061.Valid := by decide +kernel

def observationWindow0062 : ObservationWindow :=
  ⟨⟨533,by decide⟩,⟨(11/16:ℚ),(3/4:ℚ)⟩,.between⟩
theorem observation_window_0062_valid : observationWindow0062.Valid := by decide +kernel

def observationWindow0063 : ObservationWindow :=
  ⟨⟨534,by decide⟩,⟨(3/4:ℚ),(13/16:ℚ)⟩,.between⟩
theorem observation_window_0063_valid : observationWindow0063.Valid := by decide +kernel

def observationWindow0064 : ObservationWindow :=
  ⟨⟨535,by decide⟩,⟨(13/16:ℚ),(7/8:ℚ)⟩,.between⟩
theorem observation_window_0064_valid : observationWindow0064.Valid := by decide +kernel

def observationWindow0065 : ObservationWindow :=
  ⟨⟨536,by decide⟩,⟨(7/8:ℚ),(15/16:ℚ)⟩,.between⟩
theorem observation_window_0065_valid : observationWindow0065.Valid := by decide +kernel

def observationWindowsBatch10 : List ObservationWindow := [observationWindow0060,observationWindow0061,observationWindow0062,observationWindow0063,observationWindow0064,observationWindow0065]
theorem observation_windows_batch10_valid : ∀ w ∈ observationWindowsBatch10,w.Valid := by
  intro w hw
  simp only [observationWindowsBatch10,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact observation_window_0060_valid
  · exact observation_window_0061_valid
  · exact observation_window_0062_valid
  · exact observation_window_0063_valid
  · exact observation_window_0064_valid
  · exact observation_window_0065_valid

theorem observation_windows_batch10_chain :
    ObservationChain (9/16:ℚ) (15/16:ℚ) observationWindowsBatch10 := by decide +kernel

end Mukanov.Bosonic

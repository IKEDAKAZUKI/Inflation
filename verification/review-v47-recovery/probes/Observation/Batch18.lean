import Mukanov.Bosonic.ObservationCertificates
import Mukanov.FiniteTurn.Observation.Batch16

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 100000000
namespace Mukanov.Bosonic

def observationWindow0108 : ObservationWindow :=
  ⟨⟨577,by decide⟩,⟨(55/16:ℚ),(7/2:ℚ)⟩,.after⟩
theorem observation_window_0108_valid : observationWindow0108.Valid := by decide +kernel

def observationWindow0109 : ObservationWindow :=
  ⟨⟨578,by decide⟩,⟨(7/2:ℚ),(57/16:ℚ)⟩,.after⟩
theorem observation_window_0109_valid : observationWindow0109.Valid := by decide +kernel

def observationWindow0110 : ObservationWindow :=
  ⟨⟨579,by decide⟩,⟨(57/16:ℚ),(29/8:ℚ)⟩,.after⟩
theorem observation_window_0110_valid : observationWindow0110.Valid := by decide +kernel

def observationWindow0111 : ObservationWindow :=
  ⟨⟨580,by decide⟩,⟨(29/8:ℚ),(59/16:ℚ)⟩,.after⟩
theorem observation_window_0111_valid : observationWindow0111.Valid := by decide +kernel

def observationWindow0112 : ObservationWindow :=
  ⟨⟨581,by decide⟩,⟨(59/16:ℚ),(15/4:ℚ)⟩,.after⟩
theorem observation_window_0112_valid : observationWindow0112.Valid := by decide +kernel

def observationWindow0113 : ObservationWindow :=
  ⟨⟨582,by decide⟩,⟨(15/4:ℚ),(61/16:ℚ)⟩,.after⟩
theorem observation_window_0113_valid : observationWindow0113.Valid := by decide +kernel

def observationWindowsBatch18 : List ObservationWindow := [observationWindow0108,observationWindow0109,observationWindow0110,observationWindow0111,observationWindow0112,observationWindow0113]
theorem observation_windows_batch18_valid : ∀ w ∈ observationWindowsBatch18,w.Valid := by
  intro w hw
  simp only [observationWindowsBatch18,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact observation_window_0108_valid
  · exact observation_window_0109_valid
  · exact observation_window_0110_valid
  · exact observation_window_0111_valid
  · exact observation_window_0112_valid
  · exact observation_window_0113_valid

theorem observation_windows_batch18_chain :
    ObservationChain (55/16:ℚ) (61/16:ℚ) observationWindowsBatch18 := by decide +kernel

end Mukanov.Bosonic

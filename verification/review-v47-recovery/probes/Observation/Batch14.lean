import Mukanov.Bosonic.ObservationCertificates
import Mukanov.FiniteTurn.Observation.Batch12

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 100000000
namespace Mukanov.Bosonic

def observationWindow0084 : ObservationWindow :=
  ⟨⟨553,by decide⟩,⟨(31/16:ℚ),(2/1:ℚ)⟩,.after⟩
theorem observation_window_0084_valid : observationWindow0084.Valid := by decide +kernel

def observationWindow0085 : ObservationWindow :=
  ⟨⟨554,by decide⟩,⟨(2/1:ℚ),(33/16:ℚ)⟩,.after⟩
theorem observation_window_0085_valid : observationWindow0085.Valid := by decide +kernel

def observationWindow0086 : ObservationWindow :=
  ⟨⟨555,by decide⟩,⟨(33/16:ℚ),(17/8:ℚ)⟩,.after⟩
theorem observation_window_0086_valid : observationWindow0086.Valid := by decide +kernel

def observationWindow0087 : ObservationWindow :=
  ⟨⟨556,by decide⟩,⟨(17/8:ℚ),(35/16:ℚ)⟩,.after⟩
theorem observation_window_0087_valid : observationWindow0087.Valid := by decide +kernel

def observationWindow0088 : ObservationWindow :=
  ⟨⟨557,by decide⟩,⟨(35/16:ℚ),(9/4:ℚ)⟩,.after⟩
theorem observation_window_0088_valid : observationWindow0088.Valid := by decide +kernel

def observationWindow0089 : ObservationWindow :=
  ⟨⟨558,by decide⟩,⟨(9/4:ℚ),(37/16:ℚ)⟩,.after⟩
theorem observation_window_0089_valid : observationWindow0089.Valid := by decide +kernel

def observationWindowsBatch14 : List ObservationWindow := [observationWindow0084,observationWindow0085,observationWindow0086,observationWindow0087,observationWindow0088,observationWindow0089]
theorem observation_windows_batch14_valid : ∀ w ∈ observationWindowsBatch14,w.Valid := by
  intro w hw
  simp only [observationWindowsBatch14,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact observation_window_0084_valid
  · exact observation_window_0085_valid
  · exact observation_window_0086_valid
  · exact observation_window_0087_valid
  · exact observation_window_0088_valid
  · exact observation_window_0089_valid

theorem observation_windows_batch14_chain :
    ObservationChain (31/16:ℚ) (37/16:ℚ) observationWindowsBatch14 := by decide +kernel

end Mukanov.Bosonic

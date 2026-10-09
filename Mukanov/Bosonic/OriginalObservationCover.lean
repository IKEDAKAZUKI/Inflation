import Mukanov.FiniteTurn.ObservationInteger.Batch19
import Mukanov.FiniteTurn.ObservationInteger.Batch20
import Mukanov.FiniteTurn.ObservationInteger.Batch21
import Mukanov.FiniteTurn.ObservationInteger.Batch22
import Mukanov.FiniteTurn.ObservationInteger.Batch23
import Mukanov.FiniteTurn.ObservationInteger.Batch24

/-! The complete original observation interval with no numerical premises. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mukanov.Bosonic

def originalIntegerObservationWindows : List ObservationWindow := integerObservationWindowsBatch00 ++ (integerObservationWindowsBatch01 ++ (integerObservationWindowsBatch02 ++ (integerObservationWindowsBatch03 ++ (integerObservationWindowsBatch04 ++ (integerObservationWindowsBatch05 ++ (integerObservationWindowsBatch06 ++ (integerObservationWindowsBatch07 ++ (integerObservationWindowsBatch08 ++ (integerObservationWindowsBatch09 ++ (integerObservationWindowsBatch10 ++ (integerObservationWindowsBatch11 ++ (integerObservationWindowsBatch12 ++ (integerObservationWindowsBatch13 ++ (integerObservationWindowsBatch14 ++ (integerObservationWindowsBatch15 ++ (integerObservationWindowsBatch16 ++ (integerObservationWindowsBatch17 ++ (integerObservationWindowsBatch18 ++ (integerObservationWindowsBatch19 ++ (integerObservationWindowsBatch20 ++ (integerObservationWindowsBatch21 ++ (integerObservationWindowsBatch22 ++ (integerObservationWindowsBatch23 ++ (integerObservationWindowsBatch24))))))))))))))))))))))))

theorem original_integer_observation_count : originalIntegerObservationWindows.length=149 := by decide +kernel

theorem original_integer_observation_valid : ∀ w ∈ originalIntegerObservationWindows,IntegerObservation.Valid w := by
  intro w hw
  simp only [originalIntegerObservationWindows,List.mem_append] at hw
  rcases hw with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18 | h19 | h20 | h21 | h22 | h23 | h24
  · exact integer_observation_windows_batch00_valid w h0
  · exact integer_observation_windows_batch01_valid w h1
  · exact integer_observation_windows_batch02_valid w h2
  · exact integer_observation_windows_batch03_valid w h3
  · exact integer_observation_windows_batch04_valid w h4
  · exact integer_observation_windows_batch05_valid w h5
  · exact integer_observation_windows_batch06_valid w h6
  · exact integer_observation_windows_batch07_valid w h7
  · exact integer_observation_windows_batch08_valid w h8
  · exact integer_observation_windows_batch09_valid w h9
  · exact integer_observation_windows_batch10_valid w h10
  · exact integer_observation_windows_batch11_valid w h11
  · exact integer_observation_windows_batch12_valid w h12
  · exact integer_observation_windows_batch13_valid w h13
  · exact integer_observation_windows_batch14_valid w h14
  · exact integer_observation_windows_batch15_valid w h15
  · exact integer_observation_windows_batch16_valid w h16
  · exact integer_observation_windows_batch17_valid w h17
  · exact integer_observation_windows_batch18_valid w h18
  · exact integer_observation_windows_batch19_valid w h19
  · exact integer_observation_windows_batch20_valid w h20
  · exact integer_observation_windows_batch21_valid w h21
  · exact integer_observation_windows_batch22_valid w h22
  · exact integer_observation_windows_batch23_valid w h23
  · exact integer_observation_windows_batch24_valid w h24

theorem original_integer_observation_chain : ObservationChain (-3) 6 originalIntegerObservationWindows := by
  unfold originalIntegerObservationWindows
  have h := observation_chain_append (-3/1:ℚ) (-43/16:ℚ) (6/1:ℚ) _ _ integer_observation_windows_batch00_chain (observation_chain_append (-43/16:ℚ) (-37/16:ℚ) (6/1:ℚ) _ _ integer_observation_windows_batch01_chain (observation_chain_append (-37/16:ℚ) (-31/16:ℚ) (6/1:ℚ) _ _ integer_observation_windows_batch02_chain (observation_chain_append (-31/16:ℚ) (-25/16:ℚ) (6/1:ℚ) _ _ integer_observation_windows_batch03_chain (observation_chain_append (-25/16:ℚ) (-19/16:ℚ) (6/1:ℚ) _ _ integer_observation_windows_batch04_chain (observation_chain_append (-19/16:ℚ) (-13/16:ℚ) (6/1:ℚ) _ _ integer_observation_windows_batch05_chain (observation_chain_append (-13/16:ℚ) (-7/16:ℚ) (6/1:ℚ) _ _ integer_observation_windows_batch06_chain (observation_chain_append (-7/16:ℚ) (-3/16:ℚ) (6/1:ℚ) _ _ integer_observation_windows_batch07_chain (observation_chain_append (-3/16:ℚ) (3/16:ℚ) (6/1:ℚ) _ _ integer_observation_windows_batch08_chain (observation_chain_append (3/16:ℚ) (9/16:ℚ) (6/1:ℚ) _ _ integer_observation_windows_batch09_chain (observation_chain_append (9/16:ℚ) (15/16:ℚ) (6/1:ℚ) _ _ integer_observation_windows_batch10_chain (observation_chain_append (15/16:ℚ) (19/16:ℚ) (6/1:ℚ) _ _ integer_observation_windows_batch11_chain (observation_chain_append (19/16:ℚ) (25/16:ℚ) (6/1:ℚ) _ _ integer_observation_windows_batch12_chain (observation_chain_append (25/16:ℚ) (31/16:ℚ) (6/1:ℚ) _ _ integer_observation_windows_batch13_chain (observation_chain_append (31/16:ℚ) (37/16:ℚ) (6/1:ℚ) _ _ integer_observation_windows_batch14_chain (observation_chain_append (37/16:ℚ) (43/16:ℚ) (6/1:ℚ) _ _ integer_observation_windows_batch15_chain (observation_chain_append (43/16:ℚ) (49/16:ℚ) (6/1:ℚ) _ _ integer_observation_windows_batch16_chain (observation_chain_append (49/16:ℚ) (55/16:ℚ) (6/1:ℚ) _ _ integer_observation_windows_batch17_chain (observation_chain_append (55/16:ℚ) (61/16:ℚ) (6/1:ℚ) _ _ integer_observation_windows_batch18_chain (observation_chain_append (61/16:ℚ) (67/16:ℚ) (6/1:ℚ) _ _ integer_observation_windows_batch19_chain (observation_chain_append (67/16:ℚ) (73/16:ℚ) (6/1:ℚ) _ _ integer_observation_windows_batch20_chain (observation_chain_append (73/16:ℚ) (79/16:ℚ) (6/1:ℚ) _ _ integer_observation_windows_batch21_chain (observation_chain_append (79/16:ℚ) (85/16:ℚ) (6/1:ℚ) _ _ integer_observation_windows_batch22_chain (observation_chain_append (85/16:ℚ) (91/16:ℚ) (6/1:ℚ) _ _ integer_observation_windows_batch23_chain (integer_observation_windows_batch24_chain))))))))))))))))))))))))

  simpa only [div_one] using h

theorem original_observation_full_certificate :
    ∀ N ∈ finiteTurnObservationInterval,
      0<finiteTurnXi originalFiniteTurn N ∧
      (finiteTurnResponseDet originalFiniteTurn N=0 ↔ N=observedRootOne ∨ N=observedRootTwo) ∧
      (finiteTurnResponseDet originalFiniteTurn N<0 ↔ observedRootOne<N ∧ N<observedRootTwo) :=
  IntegerObservation.original_from_cover originalIntegerObservationWindows
    original_integer_observation_chain original_integer_observation_valid

end Mukanov.Bosonic

import Mukanov.FiniteTurn.CellChainData
import Mukanov.FiniteTurn.Cells.Links08
import Mukanov.FiniteTurn.Cells.Batch11

/-! Exact integer endpoint agreement for one bounded batch. -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
namespace Mukanov

theorem original_cells_batch11_linked :
    AnchoredCellChain ((-305/64):ℚ) originalCell0351.rightAnchor ((-289/64):ℚ) originalCell0383.rightAnchor originalCellsBatch11 := by
  decide +kernel

end Mukanov

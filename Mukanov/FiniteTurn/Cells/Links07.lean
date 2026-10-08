import Mukanov.FiniteTurn.CellChainData
import Mukanov.FiniteTurn.Cells.Links04
import Mukanov.FiniteTurn.Cells.Batch07

/-! Exact integer endpoint agreement for one bounded batch. -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
namespace Mukanov

theorem original_cells_batch07_linked :
    AnchoredCellChain ((-691/128):ℚ) originalCell0223.rightAnchor ((-675/128):ℚ) originalCell0255.rightAnchor originalCellsBatch07 := by
  decide +kernel

end Mukanov

import Mukanov.FiniteTurn.CellChainData
import Mukanov.FiniteTurn.Cells.Links01
import Mukanov.FiniteTurn.Cells.Batch04

/-! Exact integer endpoint agreement for one bounded batch. -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
namespace Mukanov

theorem original_cells_batch04_linked :
    AnchoredCellChain ((-23/4):ℚ) originalCell0127.rightAnchor ((-723/128):ℚ) originalCell0159.rightAnchor originalCellsBatch04 := by
  decide +kernel

end Mukanov

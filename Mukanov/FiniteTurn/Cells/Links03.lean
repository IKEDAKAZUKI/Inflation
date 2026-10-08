import Mukanov.FiniteTurn.CellChainData
import Mukanov.FiniteTurn.Cells.Links00
import Mukanov.FiniteTurn.Cells.Batch03

/-! Exact integer endpoint agreement for one bounded batch. -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
namespace Mukanov

theorem original_cells_batch03_linked :
    AnchoredCellChain ((-93/16):ℚ) originalCell0095.rightAnchor ((-23/4):ℚ) originalCell0127.rightAnchor originalCellsBatch03 := by
  decide +kernel

end Mukanov

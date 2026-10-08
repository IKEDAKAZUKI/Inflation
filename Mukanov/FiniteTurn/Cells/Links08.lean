import Mukanov.FiniteTurn.CellChainData
import Mukanov.FiniteTurn.Cells.Links05
import Mukanov.FiniteTurn.Cells.Batch08

/-! Exact integer endpoint agreement for one bounded batch. -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
namespace Mukanov

theorem original_cells_batch08_linked :
    AnchoredCellChain ((-675/128):ℚ) originalCell0255.rightAnchor ((-659/128):ℚ) originalCell0287.rightAnchor originalCellsBatch08 := by
  decide +kernel

end Mukanov

import Mukanov.FiniteTurn.Cells.Batch17
import Mukanov.FiniteTurn.Cells.Batch18
import Mukanov.FiniteTurn.Cells.Batch19
import Mukanov.FiniteTurn.CellChainData
import Mukanov.FiniteTurn.Cells.Batch00

/-! Exact integer endpoint agreement for one bounded batch. -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
namespace Mukanov

theorem original_cells_batch00_linked :
    AnchoredCellChain (-6:ℚ) initialCellAnchor ((-95/16):ℚ) originalCell0031.rightAnchor originalCellsBatch00 := by
  decide +kernel

end Mukanov

import Mukanov.FiniteTurn.Cells.Batch17
import Mukanov.FiniteTurn.Cells.Batch18
import Mukanov.FiniteTurn.Cells.Batch19
import Mukanov.FiniteTurn.CellChainData
import Mukanov.FiniteTurn.Cells.Batch01

/-! Exact integer endpoint agreement for one bounded batch. -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
namespace Mukanov

theorem original_cells_batch01_linked :
    AnchoredCellChain ((-95/16):ℚ) originalCell0031.rightAnchor ((-47/8):ℚ) originalCell0063.rightAnchor originalCellsBatch01 := by
  decide +kernel

end Mukanov

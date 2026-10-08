import Mukanov.FiniteTurn.CellChainData
import Mukanov.FiniteTurn.Cells.Links14
import Mukanov.FiniteTurn.Cells.Batch17

/-! Exact integer endpoint agreement for one bounded batch. -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
namespace Mukanov

theorem original_cells_batch17_linked :
    AnchoredCellChain ((11/8):ℚ) originalCell0543.rightAnchor ((27/8):ℚ) originalCell0575.rightAnchor originalCellsBatch17 := by
  decide +kernel

end Mukanov

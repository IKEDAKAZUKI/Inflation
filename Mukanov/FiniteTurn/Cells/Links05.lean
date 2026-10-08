import Mukanov.FiniteTurn.CellChainData
import Mukanov.FiniteTurn.Cells.Links02
import Mukanov.FiniteTurn.Cells.Batch05

/-! Exact integer endpoint agreement for one bounded batch. -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
namespace Mukanov

theorem original_cells_batch05_linked :
    AnchoredCellChain ((-723/128):ℚ) originalCell0159.rightAnchor ((-707/128):ℚ) originalCell0191.rightAnchor originalCellsBatch05 := by
  decide +kernel

end Mukanov

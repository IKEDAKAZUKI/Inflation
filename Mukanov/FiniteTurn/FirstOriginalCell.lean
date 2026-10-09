import Mukanov.FiniteTurn.Cells.Batch00

namespace Mukanov
/-- The first independently checked cell of the original-model certificate. -/
def firstOriginalCell : FiniteTurnCellData := originalCell0000

theorem first_original_cell_valid : firstOriginalCell.Valid := original_cell_0000_valid
end Mukanov
